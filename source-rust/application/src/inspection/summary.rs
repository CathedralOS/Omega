// Formats a `TerminalModule` into the line-oriented text dump printed by `omega psi inspect`.
//
// In machine and block signatures (`proof_formals`), we print erased proof
// formals as `source:<position>:<type_identity>` in their own `erased_proofs=`
// column so checked proof evidence is never confused with a runtime ABI slot.

use semantic_vocabulary::{ServiceId, StructuralTypeId};
use std::fmt::{self, Write};
use terminal_psi::{
    ByteSequenceCarrier, OperationKind, StructuralArgument, StructuralTypeShape,
    TerminalMachineResult, TerminalModule, Terminator,
};

pub(crate) fn format_entry(entry: Option<terminal_psi::TargetMachineCallable>) -> String {
    use terminal_psi::TargetMachineCallable;
    match entry {
        Some(TargetMachineCallable::Machine(machine)) => format!("machine:{}", machine.get()),
        Some(TargetMachineCallable::Boundary(boundary)) => format!("boundary:{}", boundary.get()),
        None => "none".to_owned(),
    }
}

pub fn terminal_summary(selected_machine: &str, module: &TerminalModule) -> String {
    let mut output = String::new();
    let _ = writeln!(
        output,
        "psi selected_machine={} entry={}",
        selected_machine,
        format_entry(module.entry)
    );
    for candidate in &module.interfaces.provider_candidates {
        let _ = writeln!(
            output,
            "provider_candidate boundary=boundary:{} requirement={} provider={} candidate={} callable=machine:{}",
            candidate.boundary.get(),
            module
                .identities
                .text(candidate.requirement_identity)
                .unwrap_or_default(),
            module
                .identities
                .text(candidate.provider_identity)
                .unwrap_or_default(),
            module
                .identities
                .text(candidate.candidate_identity)
                .unwrap_or_default(),
            candidate.candidate.get(),
        );
    }
    for export in &module.interfaces.provider_exports {
        let schema = module
            .identities
            .text(export.schema_declaration)
            .unwrap_or_default();
        let application = module
            .identities
            .text(export.schema_application)
            .unwrap_or_default();
        let provider = module
            .identities
            .text(export.provider_identity)
            .unwrap_or_default();
        for member in &export.members {
            let _ = writeln!(
                output,
                "provider_export schema={} application={} provider={} boundary=boundary:{} callable=machine:{}",
                schema,
                application,
                provider,
                member.boundary.get(),
                member.machine.get(),
            );
        }
    }
    for input in &module.access.access_view_inputs {
        let _ = writeln!(output, "access_input {input:?}");
    }
    for declaration in &module.types.structural_types {
        let _ = writeln!(
            output,
            "type id=type:{} identity={} shape={} copyable={}",
            declaration.id.get(),
            module
                .identities
                .text(declaration.identity)
                .unwrap_or_default(),
            format_type_shape(&declaration.shape),
            declaration.is_copyable()
        );
    }
    for declaration in &module.types.structural_domains {
        let _ = writeln!(
            output,
            "domain id=domain:{} identity={} carrier=type:{} content_projection={:?}",
            declaration.id.get(),
            module
                .identities
                .text(declaration.identity)
                .unwrap_or_default(),
            declaration.carrier.get(),
            declaration.content_projection
        );
    }
    for declaration in &module.interfaces.services {
        let _ = writeln!(
            output,
            "service id=service:{} identity={} parents={}",
            declaration.id.get(),
            module
                .identities
                .text(declaration.identity)
                .unwrap_or_default(),
            bracketed(&declaration.parents, |formatter, parent| write!(
                formatter,
                "service:{}",
                parent.get()
            ))
        );
    }
    for boundary in &module.interfaces.boundary_machines {
        let _ = writeln!(
            output,
            "boundary id=boundary:{} identity={} attachment={} services={} requirements={}",
            boundary.id.get(),
            module
                .identities
                .text(boundary.identity)
                .unwrap_or_default(),
            attachment_identity(module, boundary.attachment),
            service_ceiling(module, &boundary.published_service_ceiling),
            bracketed(&boundary.requires, |formatter, requirement| write!(
                formatter,
                "argument:{}:domain:{}:path:{:?}",
                requirement.argument_index,
                requirement.domain.get(),
                requirement.path
            ))
        );
    }
    for machine in &module.machines {
        write_machine_summary(&mut output, module, machine);
    }
    output
}

fn scalar_name(scalar: semantic_vocabulary::ScalarType) -> impl fmt::Display {
    use semantic_vocabulary::{IntegerSign, IntegerWidth, ScalarType};
    fmt::from_fn(move |output| match scalar {
        ScalarType::UnsizedBoolean => output.write_str("bool"),
        ScalarType::BooleanBits(width) => write!(output, "bool{}", width.bits()),
        ScalarType::IeeeFloat(format) => write!(output, "f{}", format.byte_size() * 8),
        ScalarType::Callable(contract) => write!(output, "callable:{}", contract.get()),
        ScalarType::Integer(integer) => {
            let prefix = match integer.sign() {
                IntegerSign::Signed => "i",
                IntegerSign::Unsigned => "u",
            };
            match integer.width() {
                Some(IntegerWidth::Bits(bits)) if integer.is_address() => {
                    write!(output, "address:{bits}")
                }
                Some(IntegerWidth::Bits(bits)) => write!(output, "{prefix}{bits}"),
                Some(IntegerWidth::Parameter(parameter)) => write!(
                    output,
                    "{prefix}(machine:{},value:{})",
                    parameter.owner.get(),
                    parameter.value.get()
                ),
                None => output.write_str(match integer.sign() {
                    IntegerSign::Signed => "Int",
                    IntegerSign::Unsigned => "Nat",
                }),
            }
        }
    })
}

fn scalar_formals(values: &[terminal_psi::ValueDeclaration]) -> impl fmt::Display + '_ {
    bracketed(values, |output, value| {
        write!(
            output,
            "value:{}:{}:qualifications:{}",
            value.id.get(),
            scalar_name(value.scalar_type),
            value.qualifications.get()
        )
    })
}

fn format_type_shape(shape: &StructuralTypeShape) -> impl fmt::Display + '_ {
    fmt::from_fn(move |formatter| match shape {
        StructuralTypeShape::TypeParameter => formatter.write_str("unresolved type parameter"),
        StructuralTypeShape::Opaque => formatter.write_str("opaque"),
        StructuralTypeShape::BorrowingOpaque { lifetime_count } => {
            write!(
                formatter,
                "opaque ({lifetime_count} retained lifetime parameters)"
            )
        }
        StructuralTypeShape::Reference { referent, access } => {
            write!(
                formatter,
                "reference(referent=type:{},access={access:?})",
                referent.get()
            )
        }
        StructuralTypeShape::PrimitiveScalar(scalar_type) => {
            write!(formatter, "primitive_scalar({})", scalar_name(*scalar_type))
        }
        StructuralTypeShape::AtomicCell(cell) => write!(formatter, "atomic_cell({cell:?})"),
        StructuralTypeShape::ByteSequence(carrier) => match carrier {
            ByteSequenceCarrier::BorrowedView { .. } => {
                formatter.write_str("byte_sequence(borrowed_view)")
            }
            ByteSequenceCarrier::BoundedView { capacity, .. } => {
                write!(formatter, "byte_sequence(bounded_view,capacity={capacity})")
            }
            ByteSequenceCarrier::BoundedOwned { capacity } => {
                write!(
                    formatter,
                    "byte_sequence(bounded_owned,capacity={capacity})"
                )
            }
        },
        StructuralTypeShape::Record { fields, .. } => {
            write!(formatter, "record(fields={})", fields.len())
        }
        StructuralTypeShape::FixedArray { element, length } => {
            write!(
                formatter,
                "fixed_array(element=type:{},length={length})",
                element.get()
            )
        }
        StructuralTypeShape::ElementView { element, .. } => {
            write!(formatter, "element_view(element=type:{})", element.get())
        }
        StructuralTypeShape::Sum { cases } => write!(formatter, "sum(cases={})", cases.len()),
        StructuralTypeShape::Mixed { fields, cases } => {
            write!(
                formatter,
                "mixed(fields={},cases={})",
                fields.len(),
                cases.len()
            )
        }
        StructuralTypeShape::TargetSum { fields, cases, .. } => {
            write!(
                formatter,
                "target_sum(fields={},cases={})",
                fields.len(),
                cases.len()
            )
        }
    })
}

fn write_machine_summary(
    output: &mut String,
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) {
    let _ = writeln!(
        output,
        "machine id=machine:{} attachment={} result={} services={}",
        machine.id.get(),
        attachment_identity(module, machine.attachment),
        match machine.result {
            TerminalMachineResult::Unit => "unit",
            TerminalMachineResult::Scalar(_) => "scalar",
            TerminalMachineResult::Structural(_) => "structural",
        },
        service_ceiling(module, &machine.published_service_ceiling)
    );
    if let Some(terminal_psi::TerminalRankedScc::Natural(components)) = &machine.ranked_scc {
        for component in components {
            let _ = writeln!(
                output,
                "control_cycle machine=machine:{} component={} ranking=natural",
                machine.id.get(),
                terminal_semantics::control_graph::control_cycle_identity(machine, component).get(),
            );
        }
    }
    let _ = writeln!(
        output,
        "signature machine=machine:{} runtime_scalars={} erased_scalars={} erased_proofs={}",
        machine.id.get(),
        scalar_formals(&machine.parameters),
        scalar_formals(&machine.contract.erased_scalar_formals),
        proof_formals(module, &machine.contract.erased_proof_formals),
    );
    for (index, parameter) in machine.structural_parameters.iter().enumerate() {
        let _ = writeln!(
            output,
            "parameter machine=machine:{} index={} place=place:{} type={} multiplicity={:?} qualifications={} projected_qualifications={:?}",
            machine.id.get(),
            index,
            parameter.place.get(),
            structural_type_identity(module, parameter.structural_type).unwrap_or("unknown"),
            parameter.multiplicity,
            bracketed(&parameter.qualifications, |formatter, domain| write!(
                formatter,
                "domain:{}",
                domain.get()
            )),
            parameter.projected_qualifications,
        );
    }
    for claim in &machine.entry_claims {
        let _ = writeln!(
            output,
            "claim machine=machine:{} id=claim:{} input=place:{}",
            machine.id.get(),
            claim.claim.get(),
            claim.input.get()
        );
    }
    for block in &machine.blocks {
        let _ = writeln!(
            output,
            "block_signature machine=machine:{} block=block:{} runtime_scalars={} erased_scalars={} erased_proofs={}",
            machine.id.get(),
            block.id.get(),
            scalar_formals(&block.parameters),
            scalar_formals(&block.erased_scalar_formals),
            proof_formals(module, &block.erased_proof_formals),
        );
        for (index, parameter) in block.structural_parameters.iter().enumerate() {
            let _ = writeln!(
                output,
                "block_parameter machine=machine:{} block=block:{} index={} declaration={parameter:?}",
                machine.id.get(),
                block.id.get(),
                index,
            );
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.structural() {
                let _ = writeln!(
                    output,
                    "structural_result machine=machine:{} operation=operation:{} place=place:{} type=type:{} multiplicity={:?} qualifications={} projected_qualifications={:?} additional_input_qualifications={:?} qualification_establishments={:?} claims={:?}",
                    machine.id.get(),
                    operation.id.get(),
                    result.place.get(),
                    result.structural_type.get(),
                    result.multiplicity,
                    bracketed(&result.qualifications, |output, domain| write!(
                        output,
                        "domain:{}",
                        domain.get()
                    )),
                    result.projected_qualifications,
                    result.additional_input_qualifications,
                    result.qualification_establishments,
                    result.claims,
                );
            }
            write_operation_summary(output, module, machine.id.get(), block.id.get(), operation);
        }
        match &block.terminator {
            Terminator::ReturnUnit {
                edge,
                cleanup_actions,
            } => {
                let _ = writeln!(
                    output,
                    "terminator machine=machine:{} block=block:{} kind=ReturnUnit edge=edge:{} cleanup_actions={cleanup_actions:?}",
                    machine.id.get(),
                    block.id.get(),
                    edge.get(),
                );
            }
            other @ Terminator::EliminateEmpty { .. }
            | other @ Terminator::InvokeNoNormal { .. }
            | other @ Terminator::ExternalCompletion { .. }
            | other @ Terminator::Jump { .. }
            | other @ Terminator::Conditional { .. }
            | other @ Terminator::StructuralCase { .. }
            | other @ Terminator::Return { .. }
            | other @ Terminator::ReturnStructural { .. }
            | other @ Terminator::Crash { .. }
            | other @ Terminator::PrivilegeExit { .. } => {
                let _ = writeln!(
                    output,
                    "terminator machine=machine:{} block=block:{} kind={other:?}",
                    machine.id.get(),
                    block.id.get()
                );
            }
        }
    }
}

fn write_operation_summary(
    output: &mut String,
    module: &TerminalModule,
    machine: u64,
    block: u64,
    operation: &terminal_psi::Operation,
) {
    match &operation.kind {
        OperationKind::CallUnit {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            ..
        } => {
            let _ = writeln!(
                output,
                "call_lanes machine=machine:{machine} block=block:{block} operation=operation:{} runtime_scalars={arguments:?} erased_scalars={erased_arguments:?} erased_proofs={erased_proof_arguments:?}",
                operation.id.get(),
            );
            let callee_attachment = module
                .machine(*callee)
                .and_then(|machine| machine.attachment)
                .and_then(|structural_type_id| structural_type_identity(module, structural_type_id))
                .unwrap_or("none");
            let _ = writeln!(
                output,
                "operation machine=machine:{machine} block=block:{block} id=operation:{} kind=CallUnit callee=machine:{} callee_attachment={} arguments={} transfers={}",
                operation.id.get(),
                callee.get(),
                callee_attachment,
                argument_places(structural_arguments),
                bracketed(claim_transfers, |formatter, transfer| write!(
                    formatter,
                    "claim:{}->argument:{}",
                    transfer.claim.get(),
                    transfer.argument_index
                ))
            );
        }
        OperationKind::BoundaryCall {
            boundary,
            structural_arguments,
            completion_receipts,
            ..
        } => {
            let identity = terminal_psi::find_boundary_machine(
                &module.interfaces.boundary_machines,
                *boundary,
            )
            .map(|boundary| {
                module
                    .identities
                    .text(boundary.identity)
                    .unwrap_or_default()
            })
            .unwrap_or("unknown");
            let _ = writeln!(
                output,
                "operation machine=machine:{machine} block=block:{block} id=operation:{} kind=BoundaryCall boundary=boundary:{} boundary_identity={} arguments={} completion_receipts={}",
                operation.id.get(),
                boundary.get(),
                identity,
                argument_places(structural_arguments),
                bracketed(completion_receipts, |formatter, receipt| write!(
                    formatter,
                    "claim:{}->argument:{}",
                    receipt.claim.get(),
                    receipt.argument_index
                ))
            );
        }
        OperationKind::PortWrite {
            service,
            port,
            value,
        } => {
            let _ = writeln!(
                output,
                "operation machine=machine:{machine} block=block:{block} id=operation:{} kind=PortWrite service=service:{} service_identity={} port=0x{port:04x} value=0x{value:02x}",
                operation.id.get(),
                service.get(),
                service_identity(module, *service).unwrap_or("unknown")
            );
        }
        other @ OperationKind::CpuSupports { .. }
        | other @ OperationKind::ActivateTaskRegister { .. }
        | other @ OperationKind::PackedIntegerUnary { .. }
        | other @ OperationKind::PackedIntegerBinary { .. }
        | other @ OperationKind::PackedIntegerTernary { .. }
        | other @ OperationKind::PackedFloatUnary { .. }
        | other @ OperationKind::PackedFloatBinary { .. }
        | other @ OperationKind::PackedFloatTernary { .. }
        | other @ OperationKind::ReadTaskRegister { .. }
        | other @ OperationKind::ReloadSegmentDescriptors { .. }
        | other @ OperationKind::ReadSegmentSelector { .. }
        | other @ OperationKind::ReadScalarApplication { .. }
        | other @ OperationKind::EstablishNativeCodeLayout { .. }
        | other @ OperationKind::MachineAddress { .. }
        | other @ OperationKind::BorrowAt { .. }
        | other @ OperationKind::UpgradeMutability { .. }
        | other @ OperationKind::StorageAddress { .. }
        | other @ OperationKind::StorageAlignment { .. }
        | other @ OperationKind::FixedArrayLength { .. }
        | other @ OperationKind::GlobalDescriptorTable { .. }
        | other @ OperationKind::FxState { .. }
        | other @ OperationKind::EstablishAccessReference { .. }
        | other @ OperationKind::EstablishReference { .. }
        | other @ OperationKind::ReleaseReference { .. }
        | other @ OperationKind::EstablishScalarArray { .. }
        | other @ OperationKind::EstablishActivationClaim { .. }
        | other @ OperationKind::ReleaseActivationClaim { .. }
        | other @ OperationKind::SplitActivationClaim { .. }
        | other @ OperationKind::MergeActivationClaim { .. }
        | other @ OperationKind::EstablishStructuralArray { .. }
        | other @ OperationKind::EstablishZeroedStructural { .. }
        | other @ OperationKind::EstablishStructuralLocal { .. }
        | other @ OperationKind::EstablishPrimitiveLocal { .. }
        | other @ OperationKind::PrimitiveScalarRead { .. }
        | other @ OperationKind::StructuralByteSequenceFieldLength { .. }
        | other @ OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | other @ OperationKind::WriteOnlyPrimitiveStore { .. }
        | other @ OperationKind::ByteSequenceStore { .. }
        | other @ OperationKind::StructuralByteSequenceFieldStore { .. }
        | other @ OperationKind::StructuralByteViewFieldStore { .. }
        | other @ OperationKind::StructuralByteSequenceFieldRead { .. }
        | other @ OperationKind::StructuralScalarFieldStore { .. }
        | other @ OperationKind::MoveStructuralField { .. }
        | other @ OperationKind::StoreStructuralField { .. }
        | other @ OperationKind::EstablishScalarCase { .. }
        | other @ OperationKind::EstablishStructuralCase { .. }
        | other @ OperationKind::StructuralCaseMembership { .. }
        | other @ OperationKind::MoveStructuralValue { .. }
        | other @ OperationKind::DecomposeStructuralValue { .. }
        | other @ OperationKind::TransformContent { .. }
        | other @ OperationKind::StructuralLeafCopy { .. }
        | other @ OperationKind::StructuralCaseLeafCopy { .. }
        | other @ OperationKind::EstablishByteSequenceConcatenation { .. }
        | other @ OperationKind::EstablishByteSequenceLiteral { .. }
        | other @ OperationKind::ByteSequenceLength { .. }
        | other @ OperationKind::ByteSequenceRead { .. }
        | other @ OperationKind::ByteSequenceWrite { .. }
        | other @ OperationKind::ByteSequenceSubslice { .. }
        | other @ OperationKind::ByteSequencePredicate { .. }
        | other @ OperationKind::ByteSequenceEqual { .. }
        | other @ OperationKind::EstablishElementView { .. }
        | other @ OperationKind::EstablishMutableElementView { .. }
        | other @ OperationKind::ElementViewLength { .. }
        | other @ OperationKind::ElementViewRead { .. }
        | other @ OperationKind::ElementViewSubslice { .. }
        | other @ OperationKind::ElementViewFixedArray { .. }
        | other @ OperationKind::ElementViewWrite { .. }
        | other @ OperationKind::EstablishTrivialAffineLocal { .. }
        | other @ OperationKind::EstablishRecord { .. }
        | other @ OperationKind::SelectMachine { .. }
        | other @ OperationKind::CallMachine { .. }
        | other @ OperationKind::Call { .. }
        | other @ OperationKind::CallStructuralScalar { .. }
        | other @ OperationKind::CallStructural { .. }
        | other @ OperationKind::CallStructuralWithScalarArguments { .. }
        | other @ OperationKind::RegisterAccess { .. }
        | other @ OperationKind::IntegerConstant { .. }
        | other @ OperationKind::BooleanConstant { .. }
        | other @ OperationKind::IeeeFloatConstant { .. }
        | other @ OperationKind::FloatResultPolicy { .. }
        | other @ OperationKind::IeeeFloatCompare { .. }
        | other @ OperationKind::ScalarRepresentationView { .. }
        | other @ OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | other @ OperationKind::ScalarStructuralField { .. }
        | other @ OperationKind::BooleanNot { .. }
        | other @ OperationKind::BooleanEqual { .. }
        | other @ OperationKind::IntegerEqual { .. }
        | other @ OperationKind::IntegerLessThan { .. }
        | other @ OperationKind::IntegerLessOrEqual { .. }
        | other @ OperationKind::IntegerBitwiseNot { .. }
        | other @ OperationKind::IntegerBitOp { .. }
        | other @ OperationKind::IntegerWiden { .. }
        | other @ OperationKind::IntegerExactCast { .. }
        | other @ OperationKind::IntegerBitwiseAnd { .. }
        | other @ OperationKind::IntegerBitwiseOr { .. }
        | other @ OperationKind::IntegerBitwiseXor { .. }
        | other @ OperationKind::WrappingIntegerShiftLeft { .. }
        | other @ OperationKind::WrappingIntegerShiftRight { .. }
        | other @ OperationKind::ExactIntegerShiftLeft { .. }
        | other @ OperationKind::ExactIntegerShiftRight { .. }
        | other @ OperationKind::ExactIntegerAdd { .. }
        | other @ OperationKind::ExactIntegerSubtract { .. }
        | other @ OperationKind::ExactIntegerMultiply { .. }
        | other @ OperationKind::ExactIntegerDivide { .. }
        | other @ OperationKind::ExactIntegerRemainder { .. }
        | other @ OperationKind::WrappingIntegerDivide { .. }
        | other @ OperationKind::WrappingIntegerRemainder { .. }
        | other @ OperationKind::SaturatingIntegerDivide { .. }
        | other @ OperationKind::SaturatingIntegerRemainder { .. }
        | other @ OperationKind::WrappingIntegerAdd { .. }
        | other @ OperationKind::SaturatingIntegerAdd { .. }
        | other @ OperationKind::WrappingIntegerSubtract { .. }
        | other @ OperationKind::SaturatingIntegerSubtract { .. }
        | other @ OperationKind::WrappingIntegerMultiply { .. }
        | other @ OperationKind::SaturatingIntegerMultiply { .. }
        | other @ OperationKind::TrappingInteger { .. }
        | other @ OperationKind::AtomicAccess { .. }
        | other @ OperationKind::ScalarSelect { .. }
        | other @ OperationKind::ScalarClassify { .. }
        | other @ OperationKind::ScalarDeclassify { .. }
        | other @ OperationKind::ReclassifyStorage { .. }
        | other @ OperationKind::AtomicFence { .. } => {
            let _ = writeln!(
                output,
                "operation machine=machine:{machine} block=block:{block} id=operation:{} kind={other:?}",
                operation.id.get()
            );
        }
    }
}

fn bracketed<'a, T>(
    items: &'a [T],
    render: impl Fn(&mut fmt::Formatter<'_>, &'a T) -> fmt::Result + 'a,
) -> impl fmt::Display + 'a {
    fmt::from_fn(move |formatter| {
        formatter.write_char('[')?;
        for (index, item) in items.iter().enumerate() {
            if index > 0 {
                formatter.write_char(',')?;
            }
            render(formatter, item)?;
        }
        formatter.write_char(']')
    })
}

fn attachment_identity(module: &TerminalModule, attachment: Option<StructuralTypeId>) -> &str {
    attachment
        .and_then(|structural_type_id| structural_type_identity(module, structural_type_id))
        .unwrap_or("none")
}

fn service_ceiling<'a>(
    module: &'a TerminalModule,
    ceiling: &'a [ServiceId],
) -> impl fmt::Display + 'a {
    bracketed(ceiling, move |formatter, service| {
        write!(
            formatter,
            "service:{}:{}",
            service.get(),
            service_identity(module, *service).unwrap_or("unknown")
        )
    })
}

fn argument_places(arguments: &[StructuralArgument]) -> impl fmt::Display + '_ {
    bracketed(arguments, |formatter, argument| {
        write!(formatter, "place:{}", argument.place.get())
    })
}

fn structural_type_identity(
    module: &TerminalModule,
    structural_type_id: StructuralTypeId,
) -> Option<&str> {
    module
        .structural_type(structural_type_id)
        .and_then(|declaration| module.identities.text(declaration.identity))
}

fn service_identity(module: &TerminalModule, service_id: ServiceId) -> Option<&str> {
    module
        .service(service_id)
        .and_then(|declaration| module.identities.text(declaration.identity))
}

fn proof_formals<'a>(
    module: &'a TerminalModule,
    formals: &'a [terminal_psi::ErasedProofFormal],
) -> impl fmt::Display + 'a {
    bracketed(formals, move |formatter, formal| {
        let (kind, position) = match formal.source {
            terminal_psi::ProofFormalSource::ValueParameter(position) => ("parameter", position),
            terminal_psi::ProofFormalSource::GenericParameter(position) => ("generic", position),
        };
        write!(
            formatter,
            "source:{kind}:{position}:{}",
            module
                .identities
                .text(formal.type_identity)
                .unwrap_or("unknown"),
        )
    })
}
