// Support module for component-description: independently derives entries,
// exports, outgoing authority, custody constraints, and service bounds from
// the embedded Psi module.
use crate::records::*;
use ::wire::digest_encoder::hex;
use semantic_vocabulary::{BoundaryMachineId, ServiceId};
use terminal_psi::{OperationKind, TerminalIdentityIndex, TerminalModule};

const DESCRIPTION_IDENTITY_DOMAIN: &[u8] = b"omega-component-description-v1";
const REQUIREMENT_CONTRACT_DOMAIN: &[u8] = b"omega-component-requirement-v1";
const CANONICAL_ENTRY_CONTRACT_DOMAIN: &[u8] = b"omega-component-canonical-entry-v1";
const PORT_MECHANISM_DOMAIN: &[u8] = b"omega-component-port-mechanism-v1";
const REGISTER_MECHANISM_DOMAIN: &[u8] = b"omega-component-register-mechanism-v1";

pub(crate) fn requirement_export_identity(
    requirement_identity: &str,
    provider_identity: &str,
    candidate_identity: &str,
) -> String {
    format!("export:requirement:{requirement_identity}|{provider_identity}|{candidate_identity}")
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExportContract {
    pub identity: std::sync::Arc<str>,
    pub contract_identity: [u8; 32],
}

pub(crate) fn component_description_identity(canonical_bytes: &[u8]) -> [u8; 32] {
    ::wire::digest_encoder::DomainDigestEncoder::content(
        DESCRIPTION_IDENTITY_DOMAIN,
        canonical_bytes,
    )
}

pub fn requirement_contract_identity(requirement_identity: &str) -> [u8; 32] {
    ::wire::digest_encoder::DomainDigestEncoder::content(
        REQUIREMENT_CONTRACT_DOMAIN,
        requirement_identity.as_bytes(),
    )
}

fn canonical_entry_label(entry: terminal_psi::TargetMachineCallable) -> String {
    match entry {
        terminal_psi::TargetMachineCallable::Machine(machine) => {
            format!("machine:{}", machine.get())
        }
        terminal_psi::TargetMachineCallable::Boundary(boundary) => {
            format!("boundary:{}", boundary.get())
        }
    }
}

pub(crate) fn identity_text(module: &TerminalModule, identity: TerminalIdentityIndex) -> &str {
    module.identities.text(identity).unwrap_or_default()
}

pub(crate) fn canonical_entry_contract_identity(
    entry: terminal_psi::TargetMachineCallable,
) -> [u8; 32] {
    let mut digest =
        ::wire::digest_encoder::DomainDigestEncoder::new(CANONICAL_ENTRY_CONTRACT_DOMAIN);
    match entry {
        terminal_psi::TargetMachineCallable::Machine(machine) => {
            digest.raw(&[1]);
            digest.raw(&machine.get().to_le_bytes());
        }
        terminal_psi::TargetMachineCallable::Boundary(boundary) => {
            digest.raw(&[2]);
            digest.raw(&boundary.get().to_le_bytes());
        }
    }
    digest.finish()
}

pub fn port_mechanism_assumption(service: ServiceId, port: u16, value: u8) -> [u8; 32] {
    let mut digest = ::wire::digest_encoder::DomainDigestEncoder::new(PORT_MECHANISM_DOMAIN);
    digest.raw(&service.get().to_le_bytes());
    digest.raw(&port.to_le_bytes());
    digest.byte(value);
    digest.finish()
}

pub fn register_mechanism_assumption(
    service: ServiceId,
    operation: terminal_psi::RegisterOperation,
) -> [u8; 32] {
    let mut digest = ::wire::digest_encoder::DomainDigestEncoder::new(REGISTER_MECHANISM_DOMAIN);
    digest.raw(&service.get().to_le_bytes());
    digest.raw(&operation.catalog_tag().to_le_bytes());
    digest.finish()
}

pub struct DerivedInventory {
    pub called_requirement_identities: Vec<std::sync::Arc<str>>, // Strictly sorted and deduplicated.
    pub entries: Vec<ComponentEntry>, // Strictly sorted and deduplicated.
    pub export_contracts: Vec<ExportContract>, // Strictly sorted and deduplicated.
    pub custody: Vec<CustodyConstraint>, // Strictly sorted and deduplicated.
    pub port_writes: Vec<(ServiceId, u16, u8)>, // Strictly sorted and deduplicated.
    pub register_accesses: Vec<(ServiceId, terminal_psi::RegisterOperation)>, // Strictly sorted and deduplicated.
    pub concrete_service_reach: Vec<ServiceId>, // Strictly sorted and deduplicated.
    pub service_bounds: Vec<InstallationServiceBound>, // Strictly sorted and deduplicated.
}

/// Derive component inventory from a sealed `CanonicalTerminalArtifact`,
/// incorporating its signed `publication_metadata().exported_machines()` into
/// `export_contracts` when the module does not declare `provider_exports`
/// (e.g., multi-export Chi modules).
pub fn derive_component_inventory_for_artifact(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
) -> Result<DerivedInventory, DescribeError> {
    let module = artifact.semantic_module();
    let mut inventory = derive_component_inventory(module)?;
    if module.interfaces.provider_exports.is_empty()
        && let Some(metadata) = artifact.publication_metadata()
        && !metadata.exported_machines().is_empty()
    {
        for exported in metadata.exported_machines() {
            let callable = terminal_psi::TargetMachineCallable::Machine(exported.machine);
            inventory.export_contracts.push(ExportContract {
                identity: format!("export:canonical:{}", canonical_entry_label(callable)).into(),
                contract_identity: canonical_entry_contract_identity(callable),
            });
        }
        if inventory.export_contracts.len() > 1 && !inventory.export_contracts.is_sorted() {
            inventory.export_contracts.sort_unstable();
        }
        inventory.export_contracts.dedup();
    }
    Ok(inventory)
}

pub fn derive_component_inventory(
    module: &TerminalModule,
) -> Result<DerivedInventory, DescribeError> {
    let mut called_boundaries = Vec::new();
    let mut port_writes = Vec::new();
    let mut register_accesses = Vec::new();
    let mut custody = Vec::new();

    let record_privilege_exit =
        |terminator: &terminal_psi::Terminator,
         register_accesses: &mut Vec<(ServiceId, terminal_psi::RegisterOperation)>| {
            if let terminal_psi::Terminator::PrivilegeExit {
                machine_control,
                interrupt_control,
                kind,
                ..
            } = *terminator
            {
                let operation = terminal_psi::RegisterOperation::PrivilegeExit(kind);
                register_accesses.push((machine_control, operation));
                register_accesses.push((interrupt_control, operation));
            }
        };
    for (machine_slot, machine) in module.machines.iter().enumerate() {
        if let Some((slab, span)) = module.machine_body(machine_slot) {
            for block_row in slab.blocks(span) {
                for op_row in slab.block_ops(block_row) {
                    let operation = &op_row.decode_operation(slab);

                    match &operation.kind {
                        OperationKind::EstablishNativeCodeLayout { .. }
                        | OperationKind::MachineAddress { .. }
                        | OperationKind::ReadScalarApplication { .. } => {}
                        OperationKind::BoundaryCall {
                            boundary,
                            completion_receipts,
                            ..
                        } => {
                            called_boundaries.push(*boundary);
                            for receipt in completion_receipts {
                                custody.push(CustodyConstraint {
                                    kind: CustodyKind::CompletionReceipt,
                                    identity: format!(
                                        "completion-receipt:{}:{}:{}:{}",
                                        boundary.get(),
                                        operation.id.get(),
                                        receipt.claim.get(),
                                        receipt.argument_index,
                                    )
                                    .into(),
                                    evidence: CustodyEvidence::ModuleDerived,
                                });
                            }
                        }
                        OperationKind::PortWrite {
                            service,
                            port,
                            value,
                        } => {
                            port_writes.push((*service, *port, *value));
                        }
                        OperationKind::ActivateTaskRegister { service, .. } => {
                            register_accesses.push((
                                *service,
                                terminal_psi::RegisterOperation::TaskRegisterActivate,
                            ));
                        }
                        OperationKind::ReloadSegmentDescriptors { service, kind, .. } => {
                            register_accesses.push((
                                *service,
                                terminal_psi::RegisterOperation::SegmentReload(*kind),
                            ));
                        }
                        OperationKind::ReadSegmentSelector { service, register } => {
                            register_accesses.push((
                                *service,
                                terminal_psi::RegisterOperation::SegmentRead(*register),
                            ));
                        }
                        OperationKind::ReadTaskRegister { service } => {
                            register_accesses.push((
                                *service,
                                terminal_psi::RegisterOperation::TaskRegisterRead,
                            ));
                        }
                        OperationKind::GlobalDescriptorTable {
                            service, operation, ..
                        } => {
                            register_accesses.push((
                                *service,
                                terminal_psi::RegisterOperation::GlobalDescriptorTable(*operation),
                            ));
                        }
                        OperationKind::FxState { .. } => {}
                        OperationKind::RegisterAccess { service, event } => {
                            if let Some(service) = service {
                                register_accesses.push((*service, event.operation()));
                            }
                        }
                        OperationKind::Call { .. }
                        | OperationKind::CallUnit { .. }
                        | OperationKind::CallStructural { .. }
                        | OperationKind::CallStructuralScalar { .. }
                        | OperationKind::CallStructuralWithScalarArguments { .. }
                        | OperationKind::CallMachine { .. } => {}
                        OperationKind::EstablishAccessReference { .. }
                        | OperationKind::BorrowAt { .. }
                        | OperationKind::UpgradeMutability { .. }
                        | OperationKind::EstablishReference { .. }
                        | OperationKind::ReleaseReference { .. }
                        | OperationKind::PackedIntegerUnary { .. }
                        | OperationKind::PackedIntegerBinary { .. }
                        | OperationKind::PackedIntegerTernary { .. }
                        | OperationKind::PackedFloatUnary { .. }
                        | OperationKind::PackedFloatBinary { .. }
                        | OperationKind::PackedFloatTernary { .. }
                        | OperationKind::EstablishScalarArray { .. }
                        | OperationKind::EstablishStructuralArray { .. }
                        | OperationKind::EstablishPrimitiveLocal { .. }
                        | OperationKind::EstablishTrivialAffineLocal { .. }
                        | OperationKind::EstablishZeroedStructural { .. }
                        | OperationKind::EstablishStructuralLocal { .. }
                        | OperationKind::EstablishRecord { .. }
                        | OperationKind::MoveStructuralValue { .. }
                        | OperationKind::DecomposeStructuralValue { .. }
                        | OperationKind::TransformContent { .. }
                        | OperationKind::EstablishScalarCase { .. }
                        | OperationKind::EstablishStructuralCase { .. }
                        | OperationKind::EstablishActivationClaim { .. }
                        | OperationKind::SplitActivationClaim { .. }
                        | OperationKind::MergeActivationClaim { .. }
                        | OperationKind::ReleaseActivationClaim { .. }
                        | OperationKind::EstablishByteSequenceLiteral { .. }
                        | OperationKind::StorageAddress { .. }
                        | OperationKind::StorageAlignment { .. }
                        | OperationKind::FixedArrayLength { .. }
                        | OperationKind::PrimitiveScalarRead { .. }
                        | OperationKind::ScalarSelect { .. }
                        | OperationKind::ScalarClassify { .. }
                        | OperationKind::ScalarDeclassify { .. }
                        | OperationKind::ReclassifyStorage { .. }
                        | OperationKind::AtomicFence { .. }
                        | OperationKind::AtomicAccess { .. }
                        | OperationKind::StructuralScalarFieldStore { .. }
                        | OperationKind::StructuralByteSequenceFieldLength { .. }
                        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                        | OperationKind::StructuralByteSequenceFieldRead { .. }
                        | OperationKind::ByteSequencePredicate { .. }
                        | OperationKind::ByteSequenceEqual { .. }
                        | OperationKind::ByteSequenceStore { .. }
                        | OperationKind::StructuralByteSequenceFieldStore { .. }
                        | OperationKind::StructuralByteViewFieldStore { .. }
                        | OperationKind::StructuralCaseMembership { .. }
                        | terminal_psi::structural_leaf_copy_pair_pattern!()
                        | OperationKind::WriteOnlyPrimitiveStore { .. }
                        | OperationKind::ByteSequenceLength { .. }
                        | OperationKind::ByteSequenceRead { .. }
                        | OperationKind::ByteSequenceWrite { .. }
                        | OperationKind::ByteSequenceSubslice { .. }
                        | terminal_psi::element_view_establish_pair_pattern!(..)
                        | OperationKind::ElementViewLength { .. }
                        | OperationKind::ElementViewRead { .. }
                        | OperationKind::ElementViewWrite { .. }
                        | OperationKind::ElementViewSubslice { .. }
                        | OperationKind::ElementViewFixedArray { .. } => {}
                        OperationKind::IntegerConstant { .. }
                        | OperationKind::SelectMachine { .. }
                        | OperationKind::BooleanConstant { .. }
                        | OperationKind::CpuSupports { .. }
                        | OperationKind::IeeeFloatConstant { .. }
                        | OperationKind::IeeeFloatCompare { .. }
                        | OperationKind::ScalarRepresentationView { .. }
                        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | OperationKind::ScalarStructuralField { .. }
                        | OperationKind::BooleanNot { .. }
                        | OperationKind::BooleanEqual { .. }
                        | OperationKind::IntegerEqual { .. }
                        | terminal_psi::integer_less_or_equal_pair_pattern!(..)
                        | OperationKind::IntegerBitwiseNot { .. }
                        | OperationKind::IntegerBitOp { .. }
                        | OperationKind::IntegerBitwiseAnd { .. }
                        | OperationKind::IntegerBitwiseOr { .. }
                        | OperationKind::IntegerBitwiseXor { .. }
                        | OperationKind::IntegerWiden { .. }
                        | OperationKind::IntegerExactCast { .. }
                        | OperationKind::WrappingIntegerShiftLeft { .. }
                        | OperationKind::WrappingIntegerShiftRight { .. }
                        | OperationKind::ExactIntegerShiftLeft { .. }
                        | OperationKind::ExactIntegerShiftRight { .. }
                        | OperationKind::WrappingIntegerAdd { .. }
                        | OperationKind::SaturatingIntegerAdd { .. }
                        | OperationKind::ExactIntegerAdd { .. }
                        | OperationKind::WrappingIntegerSubtract { .. }
                        | OperationKind::SaturatingIntegerSubtract { .. }
                        | OperationKind::ExactIntegerSubtract { .. }
                        | OperationKind::WrappingIntegerMultiply { .. }
                        | OperationKind::SaturatingIntegerMultiply { .. }
                        | OperationKind::ExactIntegerMultiply { .. }
                        | OperationKind::WrappingIntegerDivide { .. }
                        | OperationKind::SaturatingIntegerDivide { .. }
                        | OperationKind::ExactIntegerDivide { .. }
                        | OperationKind::WrappingIntegerRemainder { .. }
                        | OperationKind::SaturatingIntegerRemainder { .. }
                        | OperationKind::ExactIntegerRemainder { .. }
                        | OperationKind::TrappingInteger { .. }
                        | OperationKind::FloatResultPolicy { .. }
                        | terminal_psi::move_or_store_structural_field_pattern!()
                        | OperationKind::EstablishByteSequenceConcatenation { .. } => {}
                    }
                }
                if slab.terminator(block_row).term_tag()
                    == Some(terminal_psi::machines::body_slab::TermTag::PrivilegeExit)
                {
                    let terminator = slab.terminator(block_row).decode_terminator(slab);
                    record_privilege_exit(&terminator, &mut register_accesses);
                }
            }
        } else {
            for block in &machine.blocks {
                for operation in &block.operations {
                    match &operation.kind {
                        OperationKind::EstablishNativeCodeLayout { .. }
                        | OperationKind::MachineAddress { .. }
                        | OperationKind::ReadScalarApplication { .. } => {}
                        OperationKind::BoundaryCall {
                            boundary,
                            completion_receipts,
                            ..
                        } => {
                            called_boundaries.push(*boundary);
                            for receipt in completion_receipts {
                                custody.push(CustodyConstraint {
                                    kind: CustodyKind::CompletionReceipt,
                                    identity: format!(
                                        "completion-receipt:{}:{}:{}:{}",
                                        boundary.get(),
                                        operation.id.get(),
                                        receipt.claim.get(),
                                        receipt.argument_index,
                                    )
                                    .into(),
                                    evidence: CustodyEvidence::ModuleDerived,
                                });
                            }
                        }
                        OperationKind::PortWrite {
                            service,
                            port,
                            value,
                        } => {
                            port_writes.push((*service, *port, *value));
                        }
                        OperationKind::ActivateTaskRegister { service, .. } => {
                            register_accesses.push((
                                *service,
                                terminal_psi::RegisterOperation::TaskRegisterActivate,
                            ));
                        }
                        OperationKind::ReloadSegmentDescriptors { service, kind, .. } => {
                            register_accesses.push((
                                *service,
                                terminal_psi::RegisterOperation::SegmentReload(*kind),
                            ));
                        }
                        OperationKind::ReadSegmentSelector { service, register } => {
                            register_accesses.push((
                                *service,
                                terminal_psi::RegisterOperation::SegmentRead(*register),
                            ));
                        }
                        OperationKind::ReadTaskRegister { service } => {
                            register_accesses.push((
                                *service,
                                terminal_psi::RegisterOperation::TaskRegisterRead,
                            ));
                        }
                        OperationKind::GlobalDescriptorTable {
                            service, operation, ..
                        } => {
                            register_accesses.push((
                                *service,
                                terminal_psi::RegisterOperation::GlobalDescriptorTable(*operation),
                            ));
                        }
                        OperationKind::FxState { .. } => {}
                        OperationKind::RegisterAccess { service, event } => {
                            if let Some(service) = service {
                                register_accesses.push((*service, event.operation()));
                            }
                        }
                        OperationKind::Call { .. }
                        | OperationKind::CallUnit { .. }
                        | OperationKind::CallStructural { .. }
                        | OperationKind::CallStructuralScalar { .. }
                        | OperationKind::CallStructuralWithScalarArguments { .. }
                        | OperationKind::CallMachine { .. } => {}
                        OperationKind::EstablishAccessReference { .. }
                        | OperationKind::BorrowAt { .. }
                        | OperationKind::UpgradeMutability { .. }
                        | OperationKind::EstablishReference { .. }
                        | OperationKind::ReleaseReference { .. }
                        | OperationKind::PackedIntegerUnary { .. }
                        | OperationKind::PackedIntegerBinary { .. }
                        | OperationKind::PackedIntegerTernary { .. }
                        | OperationKind::PackedFloatUnary { .. }
                        | OperationKind::PackedFloatBinary { .. }
                        | OperationKind::PackedFloatTernary { .. }
                        | OperationKind::EstablishScalarArray { .. }
                        | OperationKind::EstablishStructuralArray { .. }
                        | OperationKind::EstablishPrimitiveLocal { .. }
                        | OperationKind::EstablishTrivialAffineLocal { .. }
                        | OperationKind::EstablishZeroedStructural { .. }
                        | OperationKind::EstablishStructuralLocal { .. }
                        | OperationKind::EstablishRecord { .. }
                        | OperationKind::MoveStructuralValue { .. }
                        | OperationKind::DecomposeStructuralValue { .. }
                        | OperationKind::TransformContent { .. }
                        | OperationKind::EstablishScalarCase { .. }
                        | OperationKind::EstablishStructuralCase { .. }
                        | OperationKind::EstablishActivationClaim { .. }
                        | OperationKind::SplitActivationClaim { .. }
                        | OperationKind::MergeActivationClaim { .. }
                        | OperationKind::ReleaseActivationClaim { .. }
                        | OperationKind::EstablishByteSequenceLiteral { .. }
                        | OperationKind::StorageAddress { .. }
                        | OperationKind::StorageAlignment { .. }
                        | OperationKind::FixedArrayLength { .. }
                        | OperationKind::PrimitiveScalarRead { .. }
                        | OperationKind::ScalarSelect { .. }
                        | OperationKind::ScalarClassify { .. }
                        | OperationKind::ScalarDeclassify { .. }
                        | OperationKind::ReclassifyStorage { .. }
                        | OperationKind::AtomicFence { .. }
                        | OperationKind::AtomicAccess { .. }
                        | OperationKind::StructuralScalarFieldStore { .. }
                        | OperationKind::StructuralByteSequenceFieldLength { .. }
                        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                        | OperationKind::StructuralByteSequenceFieldRead { .. }
                        | OperationKind::ByteSequencePredicate { .. }
                        | OperationKind::ByteSequenceEqual { .. }
                        | OperationKind::ByteSequenceStore { .. }
                        | OperationKind::StructuralByteSequenceFieldStore { .. }
                        | OperationKind::StructuralByteViewFieldStore { .. }
                        | OperationKind::StructuralCaseMembership { .. }
                        | terminal_psi::structural_leaf_copy_pair_pattern!()
                        | OperationKind::WriteOnlyPrimitiveStore { .. }
                        | OperationKind::ByteSequenceLength { .. }
                        | OperationKind::ByteSequenceRead { .. }
                        | OperationKind::ByteSequenceWrite { .. }
                        | OperationKind::ByteSequenceSubslice { .. }
                        | terminal_psi::element_view_establish_pair_pattern!(..)
                        | OperationKind::ElementViewLength { .. }
                        | OperationKind::ElementViewRead { .. }
                        | OperationKind::ElementViewWrite { .. }
                        | OperationKind::ElementViewSubslice { .. }
                        | OperationKind::ElementViewFixedArray { .. } => {}
                        OperationKind::IntegerConstant { .. }
                        | OperationKind::SelectMachine { .. }
                        | OperationKind::BooleanConstant { .. }
                        | OperationKind::CpuSupports { .. }
                        | OperationKind::IeeeFloatConstant { .. }
                        | OperationKind::IeeeFloatCompare { .. }
                        | OperationKind::ScalarRepresentationView { .. }
                        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | OperationKind::ScalarStructuralField { .. }
                        | OperationKind::BooleanNot { .. }
                        | OperationKind::BooleanEqual { .. }
                        | OperationKind::IntegerEqual { .. }
                        | terminal_psi::integer_less_or_equal_pair_pattern!(..)
                        | OperationKind::IntegerBitwiseNot { .. }
                        | OperationKind::IntegerBitOp { .. }
                        | OperationKind::IntegerBitwiseAnd { .. }
                        | OperationKind::IntegerBitwiseOr { .. }
                        | OperationKind::IntegerBitwiseXor { .. }
                        | OperationKind::IntegerWiden { .. }
                        | OperationKind::IntegerExactCast { .. }
                        | OperationKind::WrappingIntegerShiftLeft { .. }
                        | OperationKind::WrappingIntegerShiftRight { .. }
                        | OperationKind::ExactIntegerShiftLeft { .. }
                        | OperationKind::ExactIntegerShiftRight { .. }
                        | OperationKind::WrappingIntegerAdd { .. }
                        | OperationKind::SaturatingIntegerAdd { .. }
                        | OperationKind::ExactIntegerAdd { .. }
                        | OperationKind::WrappingIntegerSubtract { .. }
                        | OperationKind::SaturatingIntegerSubtract { .. }
                        | OperationKind::ExactIntegerSubtract { .. }
                        | OperationKind::WrappingIntegerMultiply { .. }
                        | OperationKind::SaturatingIntegerMultiply { .. }
                        | OperationKind::ExactIntegerMultiply { .. }
                        | OperationKind::WrappingIntegerDivide { .. }
                        | OperationKind::SaturatingIntegerDivide { .. }
                        | OperationKind::ExactIntegerDivide { .. }
                        | OperationKind::WrappingIntegerRemainder { .. }
                        | OperationKind::SaturatingIntegerRemainder { .. }
                        | OperationKind::ExactIntegerRemainder { .. }
                        | OperationKind::TrappingInteger { .. }
                        | OperationKind::FloatResultPolicy { .. }
                        | terminal_psi::move_or_store_structural_field_pattern!()
                        | OperationKind::EstablishByteSequenceConcatenation { .. } => {}
                    }
                }
                record_privilege_exit(&block.terminator, &mut register_accesses);
            }
        }
    }
    if called_boundaries.len() > 1 && !called_boundaries.is_sorted() {
        called_boundaries.sort_unstable();
    }
    called_boundaries.dedup();
    if port_writes.len() > 1 && !port_writes.is_sorted() {
        port_writes.sort_unstable();
    }
    port_writes.dedup();
    if register_accesses.len() > 1 && !register_accesses.is_sorted() {
        register_accesses.sort_unstable();
    }
    register_accesses.dedup();

    let mut called_requirement_identities = Vec::new();
    if !called_boundaries.is_empty() {
        let raw_declarations = &module.interfaces.boundary_machines;
        let declarations_strictly_sorted = raw_declarations
            .windows(2)
            .all(|pair| pair[0].id < pair[1].id);
        let sorted_declarations: Option<
            Vec<(BoundaryMachineId, &terminal_psi::BoundaryMachineDeclaration)>,
        > = (!declarations_strictly_sorted).then(|| {
            let mut declarations: Vec<(
                BoundaryMachineId,
                &terminal_psi::BoundaryMachineDeclaration,
            )> = raw_declarations
                .iter()
                .map(|declaration| (declaration.id, declaration))
                .collect();
            if declarations.len() > 1 && !declarations.is_sorted_by_key(|(id, _)| *id) {
                declarations.sort_by_key(|(id, _)| *id);
            }
            // On duplicate BoundaryMachineIds, keep the last declaration to match
            // map-overwrite semantics while avoiding allocation when already sorted.
            let mut write_index = 0;
            for read_index in 0..declarations.len() {
                if write_index > 0 && declarations[write_index - 1].0 == declarations[read_index].0
                {
                    declarations[write_index - 1] = declarations[read_index];
                } else {
                    declarations[write_index] = declarations[read_index];
                    write_index += 1;
                }
            }
            declarations.truncate(write_index);
            declarations
        });

        called_requirement_identities.reserve(called_boundaries.len());
        for boundary in &called_boundaries {
            let declaration = if let Some(declarations) = &sorted_declarations {
                let declaration_index = declarations
                    .binary_search_by_key(boundary, |(id, _)| *id)
                    .map_err(|_| DescribeError::UndeclaredBoundary(*boundary))?;
                declarations[declaration_index].1
            } else {
                let declaration_index = raw_declarations
                    .binary_search_by_key(boundary, |declaration| declaration.id)
                    .map_err(|_| DescribeError::UndeclaredBoundary(*boundary))?;
                &raw_declarations[declaration_index]
            };
            called_requirement_identities.push(std::sync::Arc::from(identity_text(
                module,
                declaration.identity,
            )));
            for schema in &declaration.program_local_root_introductions {
                custody.push(CustodyConstraint {
                    kind: CustodyKind::ProgramLocalRootIntroduction,
                    identity: format!(
                        "root-introduction:{}:{}",
                        identity_text(module, declaration.identity),
                        schema.argument_index,
                    )
                    .into(),
                    evidence: CustodyEvidence::ModuleDerived,
                });
            }
            for (guarantee_index, _guarantee) in declaration.content_guarantees.iter().enumerate() {
                custody.push(CustodyConstraint {
                    kind: CustodyKind::BoundaryContentGuarantee,
                    identity: format!(
                        "content-guarantee:{}:{guarantee_index}",
                        identity_text(module, declaration.identity)
                    )
                    .into(),
                    evidence: CustodyEvidence::ModuleDerived,
                });
            }
        }
        if called_requirement_identities.len() > 1 && !called_requirement_identities.is_sorted() {
            called_requirement_identities.sort_unstable();
        }
        called_requirement_identities.dedup();
    }

    for input in &module.access.access_view_inputs {
        custody.push(CustodyConstraint {
            kind: CustodyKind::AccessViewInput,
            identity: format!(
                "access-view:{}:{}:{}",
                input.machine.get(),
                input.position,
                identity_text(module, input.view_identity),
            )
            .into(),
            evidence: CustodyEvidence::ModuleDerived,
        });
    }
    for restored in &module.access.reborrow_restored_call_uses {
        custody.push(CustodyConstraint {
            kind: CustodyKind::ReborrowRestoredCall,
            identity: format!(
                "reborrow-call:{}:{}",
                restored.machine.get(),
                restored.operation.get(),
            )
            .into(),
            evidence: CustodyEvidence::ModuleDerived,
        });
    }

    let mut entries = Vec::new();
    if let Some(entry) = module.entry {
        entries.push(ComponentEntry {
            kind: ComponentEntryKind::Canonical,
            identity: format!("canonical-entry:{}", canonical_entry_label(entry)).into(),
            evidence: EntryEvidence::ModuleDerived,
        });
    }
    for site in &module.execution.suspension_call_sites {
        entries.push(ComponentEntry {
            kind: ComponentEntryKind::SuspensionResumption,
            identity: format!(
                "suspension-resumption:{}:{}",
                site.operation.get(),
                site.crossing.get(),
            )
            .into(),
            evidence: EntryEvidence::ModuleDerived,
        });
        custody.push(CustodyConstraint {
            kind: CustodyKind::SuspensionFrontier,
            identity: format!(
                "suspension-frontier:{}:{}:{}",
                site.operation.get(),
                site.crossing.get(),
                hex(&site.frontier_commitment),
            )
            .into(),
            evidence: CustodyEvidence::ModuleDerived,
        });
    }

    let mut concrete_service_reach: Vec<ServiceId> =
        module.interfaces.root_service_reach.concrete.clone();
    if concrete_service_reach.len() > 1 && !concrete_service_reach.is_sorted() {
        concrete_service_reach.sort_unstable();
    }
    concrete_service_reach.dedup();
    let mut service_bounds: Vec<InstallationServiceBound> = module
        .interfaces
        .root_service_reach
        .installation_dependencies
        .iter()
        .map(|dependency| {
            let mut bound = dependency.upper_bound.clone();
            if bound.len() > 1 && !bound.is_sorted() {
                bound.sort_unstable();
            }
            bound.dedup();
            InstallationServiceBound {
                requirement_identity: std::sync::Arc::from(identity_text(
                    module,
                    dependency.requirement_identity,
                )),
                bound,
            }
        })
        .collect();
    if service_bounds.len() > 1 && !service_bounds.is_sorted() {
        service_bounds.sort_unstable();
    }
    service_bounds.dedup();

    let mut export_contracts = Vec::new();
    if let Some(entry) = module.entry {
        export_contracts.push(ExportContract {
            identity: format!("export:canonical:{}", canonical_entry_label(entry)).into(),
            contract_identity: canonical_entry_contract_identity(entry),
        });
    }
    // These are whole operation records the supplier offers for owned loading.
    // Individual call candidates below also serve explicit Independent composition;
    // their presence does not publish their enclosing record.
    for record in &module.interfaces.provider_exports {
        let declaration = identity_text(module, record.schema_declaration);
        let application = identity_text(module, record.schema_application);
        let mut contract =
            ::wire::digest_encoder::DomainDigestEncoder::new(b"omega-supplier-record-v1");
        contract.string(declaration);
        contract.string(application);
        let contract_identity = contract.finish();
        export_contracts.push(ExportContract {
            identity: format!("export:provider:{}", hex(&contract_identity)).into(),
            contract_identity,
        });
    }
    for candidate in &module.interfaces.provider_candidates {
        export_contracts.push(ExportContract {
            identity: requirement_export_identity(
                identity_text(module, candidate.requirement_identity),
                identity_text(module, candidate.provider_identity),
                identity_text(module, candidate.candidate_identity),
            )
            .into(),
            contract_identity: requirement_contract_identity(identity_text(
                module,
                candidate.requirement_identity,
            )),
        });
    }
    if export_contracts.len() > 1 && !export_contracts.is_sorted() {
        export_contracts.sort_unstable();
    }
    export_contracts.dedup();

    if custody.len() > 1 && !custody.is_sorted() {
        custody.sort_unstable();
    }
    custody.dedup();
    if entries.len() > 1 && !entries.is_sorted() {
        entries.sort_unstable();
    }
    entries.dedup();

    Ok(DerivedInventory {
        called_requirement_identities,
        entries,
        export_contracts,
        custody,
        port_writes,
        register_accesses,
        concrete_service_reach,
        service_bounds,
    })
}
