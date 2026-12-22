// Encodes and decodes normalized service schemas, provider selections/exports, entry contracts,
// and sealed native intrinsics so identity-table order and contract fields round-trip losslessly.

use crate::codec_error::CodecError;
use crate::semantic_module::structural_signature_wire::Completion;
use crate::wire_fields::wire::{Reader, Writer, bounded_count};
use crate::wire_fields::{
    BoundaryPackage, Custody, Digest, Field, Flag, Id, Index, List, Optional, Text, wire_enum,
    wire_record,
};
use language_core::sealed_intrinsics::{FixedImageOperation, HostedOperation, WasmOperation};
use language_core::{
    CarryAddress, CarryCpu, CarryHostThread, CarryPolicy, CarrySuspension, DomainPredicatePresence,
};
use semantic_vocabulary::source_selections::CompositionMode;
use service_surface::ServiceEntryAuthorityFlow;
use service_surface::ServiceEntryClaim;
use service_surface::ServiceMethod;
use service_surface::ServiceProgressEstablishmentRoute;
use service_surface::ServiceProgressEstablishmentRouteKind;
use service_surface::ServiceProgressPremise;
use service_surface::ServiceProgressSubject;
use service_surface::ServiceReceiverApplication;
use service_surface::ServiceResultClaim;
use service_surface::identities::ProviderIdentityId;
use service_surface::identities::ProviderIdentityTable;
use service_surface::{
    ServiceDomainMembership, ServiceMembershipProjection, ServiceMembershipSubject,
};
use service_surface::{ServiceSurface, ServiceSynchronousInvocation};
use std::sync::Arc;
use terminal_psi::{
    ProviderExportMember, TerminalProgramEntryContract, TerminalProviderExport,
    TerminalProviderSelection, TerminalSealedNativeIntrinsic, TerminalServiceSchema,
};

wire_record! {
    Carry: CarryPolicy {
        suspension: Suspension,
        cpu: Cpu,
        host_thread: HostThread,
        address: Address,
    }
}

wire_enum! {
    Suspension: CarrySuspension, "CarrySuspension" { 1 => Forbidden, 2 => Allowed }
    Cpu: CarryCpu, "CarryCpu" { 1 => Origin, 2 => Any }
    HostThread: CarryHostThread, "CarryHostThread" { 1 => Origin, 2 => Any }
    Address: CarryAddress, "CarryAddress" { 1 => Stable, 2 => Movable }
}

struct ProviderIdentity;
impl Field<ProviderIdentityId> for ProviderIdentity {
    fn write(writer: &mut Writer, value: &ProviderIdentityId) -> Result<(), CodecError> {
        writer.u32(value.index());
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<ProviderIdentityId, CodecError> {
        Ok(ProviderIdentityId::from_index(reader.u32()?))
    }
}

struct Count;
impl Field<usize> for Count {
    fn write(writer: &mut Writer, value: &usize) -> Result<(), CodecError> {
        writer.len("service parameter count", *value)
    }
    fn read(reader: &mut Reader<'_>) -> Result<usize, CodecError> {
        usize::try_from(reader.u32()?)
            .map_err(|_| CodecError::CollectionTooLong("service parameter count"))
    }
}

const MAX_SERVICE_IDENTITY_BYTES: usize = 1 << 20;

struct Identities;
impl Field<ProviderIdentityTable> for Identities {
    fn write(
        writer: &mut Writer,
        identity_table: &ProviderIdentityTable,
    ) -> Result<(), CodecError> {
        writer.len("service identities", identity_table.texts().count())?;
        for identity_text in identity_table.texts() {
            writer.string("service identity", identity_text)?;
        }
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<ProviderIdentityTable, CodecError> {
        // Each wire string has a 4-byte length prefix; stream directly from the
        // wire buffer into the identity table without allocating an
        // intermediate `Vec<String>` or per-entry `String`.
        let count = bounded_count(reader, 4)?;
        let mut decoded_identities = ProviderIdentityTable::default();
        if count == 0 {
            return Ok(decoded_identities);
        }
        for _ in 0..count {
            let len = usize::try_from(reader.count()?)
                .map_err(|_| CodecError::StringTooLong("service identity"))?;
            let identity_text = if len == 0 {
                ""
            } else {
                if len > MAX_SERVICE_IDENTITY_BYTES {
                    return Err(CodecError::StringTooLong("service identity"));
                }
                let bytes = reader.take(len)?;
                std::str::from_utf8(bytes)
                    .map_err(|_| CodecError::InvalidUtf8("service identity"))?
            };
            if decoded_identities.id_at(identity_text).is_some() {
                return Err(CodecError::NonCanonicalOrder("repeated service identity"));
            }
            decoded_identities.intern(identity_text);
        }
        Ok(decoded_identities)
    }
}

// @Volatile: All 1-based enum discriminants below (including the retired tag 3 gap in `Hosted`)
// are fixed by `encoding.md` and `spec_tag_tables`.
wire_enum! {
    Composition: CompositionMode, "CompositionMode" {
        1 => Fused,
        2 => Independent,
    }
    SealedIntrinsic: TerminalSealedNativeIntrinsic, "TerminalSealedNativeIntrinsic" {
        1 => Hosted(operation: Hosted),
        2 => FixedImage(operation: FixedImage),
        3 => Wasm(operation: Wasm),
    }
    // Tag 3 (`ConsoleReadByte`) is retired and actively refused on both write and read so
    // obsolete artifacts cannot sneak past transport.
    Hosted: HostedOperation, "HostedOperation" {
        2 => ConsoleWriteByte,
        4 => ProcessExit,
        ; refuse HostedOperation::ConsoleReadByte =>
            CodecError::InvalidTag("retired hosted byte-read intrinsic", 3)
    }
    FixedImage: FixedImageOperation, "FixedImageOperation" {
        2 => ProgramImageRetainedSuffixStart,
    }
    Wasm: WasmOperation, "WasmOperation" {
        1 => MemoryGrow,
        2 => AtomicWait32,
        3 => AtomicWait64,
        4 => AtomicNotify,
        5 => AtomicCellWait64,
        6 => AtomicCellNotify,
    }
    PredicatePresence: DomainPredicatePresence, "DomainPredicatePresence" {
        1 => Absent,
        2 => Present,
    }
    AuthorityFlow: ServiceEntryAuthorityFlow, "ServiceEntryAuthorityFlow" {
        1 => Accepts,
    }
    ProgressKind: ServiceProgressEstablishmentRouteKind, "ServiceProgressEstablishmentRouteKind" {
        1 => CheckedRequirement,
        2 => BoundaryRequirement,
    }
    MembershipProjection: ServiceMembershipProjection, "ServiceMembershipProjection" {
        1 => Field(name: Text),
        2 => Case(name: Text),
        3 => FixedIndex(index: crate::wire_fields::U64),
    }
    SynchronousInvocation: ServiceSynchronousInvocation, "ServiceSynchronousInvocation" {
        1 => Parameter(position: crate::wire_fields::U32),
        2 => Service(name: Text),
        3 => ProjectedParameter { parameter: crate::wire_fields::U32, path: List<psi_declaration_encoding::dispatch::InvocationPathSegment> },
    }
    MembershipSubject: ServiceMembershipSubject, "ServiceMembershipSubject" { 1 => NormalResult, 2 => Input(index: crate::wire_fields::U32), 3 => NormalInput(index: crate::wire_fields::U32) }
    ProgressSubject: ServiceProgressSubject, "ServiceProgressSubject" {
        1 => Parameter(index: Count),
    }
}

wire_record! {
    Receiver: ServiceReceiverApplication {
        application: ProviderIdentity,
        trait_name: ProviderIdentity,
        trait_package_identity: BoundaryPackage,
        argument_identities: List<ProviderIdentity>,
        lifetime_argument_identities: List<ProviderIdentity>,
        requirement_identities: List<ProviderIdentity>,
    }
    EntryClaim: ServiceEntryClaim {
        parameter_index: Count,
        carrier_identity: ProviderIdentity,
        domain: Text,
        predicate_presence: PredicatePresence,
        effective_carry: Carry,
        authority_flow: AuthorityFlow,
    }
    DomainMembership: ServiceDomainMembership { subject: MembershipSubject, path: List<MembershipProjection>, domain: Text }
    ResultClaim: ServiceResultClaim {
        domain: Text,
        effective_carry: Carry,
    }
    ProgressRoute: ServiceProgressEstablishmentRoute {
        kind: ProgressKind,
        requirement_identity: ProviderIdentity,
    }
    ProgressPremise: ServiceProgressPremise {
        profile: Text,
        subject: ProgressSubject,
        subject_projections: List<Text>,
        establishment_routes: List<ProgressRoute>,
    }
    Method: ServiceMethod {
        completion: Completion,
        name: Text,
        requirement_owner: Text,
        requirement_owner_package_identity: BoundaryPackage,
        requirement_identity: ProviderIdentity,
        parameter_count: Count,
        parameter_type_identities: List<ProviderIdentity>,
        declared_type_signature: Digest,
        entry_claims: List<EntryClaim>,
        has_result: Flag,
        result_type_identity: ProviderIdentity,
        result_claims: List<ResultClaim>,
        domain_memberships: List<DomainMembership>,
        service_reach: List<Text>,
        synchronous_invocations: List<SynchronousInvocation>,
        may_suspend: Flag,
        may_block: Flag,
        admitted_same_stack_bytes: crate::wire_fields::U64,
        terminates_guarantee: Flag,
        termination_premises: List<ProgressPremise>,
    }
    Surface: ServiceSurface {
        trait_name: ProviderIdentity,
        identities: Identities,
        trait_package_identity: BoundaryPackage,
        receiver_applications: List<Receiver>,
        methods: List<Method>,
    }
}

struct SharedSurface;
impl Field<Arc<ServiceSurface>> for SharedSurface {
    fn write(writer: &mut Writer, value: &Arc<ServiceSurface>) -> Result<(), CodecError> {
        Surface::write(writer, value)
    }
    fn read(reader: &mut Reader<'_>) -> Result<Arc<ServiceSurface>, CodecError> {
        Ok(Arc::new(Surface::read(reader)?))
    }
}

wire_record! {
    Schema: TerminalServiceSchema {
        declaration: Index,
        application: Index,
        surface: SharedSurface,
    }
    EntryContract: TerminalProgramEntryContract {
        target: Text,
        entry: Id,
        schema_declaration: Index,
        schema_application: Index,
        physical_source_digest: Digest,
    }
    ProviderSelection: TerminalProviderSelection {
        target: Text,
        composition_mode: Composition,
        schema_declaration: Index,
        schema_application: Index,
        provider_declaration: Index,
        provider_identity: Index,
        provider_application: Optional<Index>,
        provider_package: BoundaryPackage,
        provider_custody: Custody,
    }
    ExportMember: ProviderExportMember {
        boundary: Id,
        machine: Id,
    }
    ProviderExport: TerminalProviderExport {
        schema_declaration: Index,
        schema_application: Index,
        provider_declaration: Index,
        provider_identity: Index,
        members: List<ExportMember>,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{TerminalIdentityTableBuilder, TerminalModule};

    #[test]
    fn complete_service_contract_and_source_choices_survive_transport() {
        let mut identities = ProviderIdentityTable::default();
        let owner = identities.intern("Service");
        let application = identities.intern("applied(Service)");
        let requirement = identities.intern("Service::exchange");
        let scalar = identities.intern("named(u32)");
        let declared_type_signature = service_surface::declared_type_signature(
            std::iter::once(identities.text(scalar)),
            identities.text(scalar),
        )
        .unwrap();
        let surface = Arc::new(ServiceSurface {
            trait_name: owner,
            identities,
            trait_package_identity: None,
            receiver_applications: vec![ServiceReceiverApplication {
                application,
                trait_name: owner,
                trait_package_identity: None,
                argument_identities: vec![scalar],
                lifetime_argument_identities: Vec::new(),
                requirement_identities: vec![requirement],
            }],
            methods: vec![ServiceMethod {
                completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                name: "exchange".into(),
                requirement_owner: "Service".into(),
                requirement_owner_package_identity: None,
                requirement_identity: requirement,
                parameter_count: 1,
                parameter_type_identities: vec![scalar],
                declared_type_signature,
                entry_claims: vec![ServiceEntryClaim {
                    parameter_index: 0,
                    carrier_identity: scalar,
                    domain: "InputDomain".into(),
                    predicate_presence: DomainPredicatePresence::Present,
                    effective_carry: CarryPolicy::STRICT,
                    authority_flow: ServiceEntryAuthorityFlow::Accepts,
                }],
                has_result: true,
                result_type_identity: scalar,
                domain_memberships: vec![
                    ServiceDomainMembership {
                        subject: ServiceMembershipSubject::Input(0),
                        path: Vec::new(),
                        domain: "InputDomain".into(),
                    },
                    ServiceDomainMembership {
                        subject: ServiceMembershipSubject::NormalResult,
                        path: Vec::new(),
                        domain: "ResultDomain".into(),
                    },
                    ServiceDomainMembership {
                        subject: ServiceMembershipSubject::NormalInput(0),
                        path: Vec::new(),
                        domain: "Stamped".into(),
                    },
                ],
                result_claims: vec![ServiceResultClaim {
                    domain: "ResultDomain".into(),
                    effective_carry: CarryPolicy::STRICT,
                }],
                service_reach: vec!["Console".into()],
                synchronous_invocations: vec![
                    ServiceSynchronousInvocation::Parameter(0),
                    ServiceSynchronousInvocation::Service("Other::call".into()),
                ],
                may_suspend: true,
                may_block: false,
                admitted_same_stack_bytes: 128,
                terminates_guarantee: true,
                termination_premises: vec![ServiceProgressPremise {
                    profile: "Finite".into(),
                    subject: ServiceProgressSubject::Parameter(0),
                    subject_projections: vec!["remaining".into()],
                    establishment_routes: vec![ServiceProgressEstablishmentRoute {
                        kind: ServiceProgressEstablishmentRouteKind::BoundaryRequirement,
                        requirement_identity: requirement,
                    }],
                }],
            }],
        });
        let mut changed = (*surface).clone();
        changed.methods[0].admitted_same_stack_bytes = 0;
        assert_ne!(
            surface.declaration_commitment(),
            changed.declaration_commitment()
        );
        let mut names = TerminalIdentityTableBuilder::default();
        let declaration = names.intern("toolchain::Service");
        let application = names.intern("applied(Service)");
        let nominal = names.intern("nominal(Provider)");
        let semantic = names.intern("toolchain::Provider");
        let schema = TerminalServiceSchema {
            declaration,
            application,
            surface,
        };
        let entry = TerminalProgramEntryContract {
            target: "linux_x86_64".into(),
            entry: semantic_vocabulary::MachineId::new(7).unwrap(),
            schema_declaration: declaration,
            schema_application: application,
            physical_source_digest: [23; 32],
        };
        let selection = TerminalProviderSelection {
            target: entry.target.clone(),
            composition_mode: CompositionMode::Independent,
            schema_declaration: declaration,
            schema_application: application,
            provider_declaration: nominal,
            provider_identity: semantic,
            provider_application: Some(semantic),
            provider_package: None,
            provider_custody:
                semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
        };
        let mut writer = Writer::default();
        Schema::write(&mut writer, &schema).unwrap();
        EntryContract::write(&mut writer, &entry).unwrap();
        ProviderSelection::write(&mut writer, &selection).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        let decoded = Schema::read(&mut reader).unwrap();
        assert_eq!(decoded, schema);
        assert_eq!(EntryContract::read(&mut reader).unwrap(), entry);
        assert_eq!(ProviderSelection::read(&mut reader).unwrap(), selection);
        assert_eq!(reader.remaining(), 0);
        assert_eq!(
            decoded.surface.identities.texts().collect::<Vec<_>>(),
            schema.surface.identities.texts().collect::<Vec<_>>()
        );

        let mut module = TerminalModule::declarations();
        module.identities = names.build();
        module.interfaces.service_schemas.push(decoded.clone());
        assert!(module.service_schema(declaration, application).is_ok());
        module.interfaces.service_schemas.push(decoded);
        assert!(module.service_schema(declaration, application).is_err());
        module.interfaces.service_schemas.pop();
        Arc::make_mut(&mut module.interfaces.service_schemas[0].surface).methods[0]
            .synchronous_invocations[0] = ServiceSynchronousInvocation::Parameter(1);
        assert!(
            module
                .service_schema(declaration, application)
                .unwrap_err()
                .contains("parameter outside the signature")
        );
        let mut no_result = schema.clone();
        let surface = Arc::make_mut(&mut no_result.surface);
        surface.methods[0].has_result = false;
        surface.methods[0].result_type_identity = ProviderIdentityId::default();
        surface.methods[0].result_claims.clear();
        surface.methods[0].declared_type_signature = service_surface::declared_type_signature(
            std::iter::once(surface.identities.text(scalar)),
            "unit",
        )
        .unwrap();
        module.interfaces.service_schemas = vec![no_result];
        assert!(
            module
                .service_schema(declaration, application)
                .unwrap_err()
                .contains("domain membership names a subject outside the signature")
        );
        let input_only = &mut Arc::make_mut(&mut module.interfaces.service_schemas[0].surface)
            .methods[0]
            .domain_memberships;
        input_only.retain(|row| matches!(row.subject, ServiceMembershipSubject::Input(_)));
        assert!(module.service_schema(declaration, application).is_ok());

        let mut bad_ordinal = module.clone();
        Arc::make_mut(&mut bad_ordinal.interfaces.service_schemas[0].surface).methods[0]
            .domain_memberships[0]
            .subject = ServiceMembershipSubject::Input(1);
        let wire = crate::module_wire::encode_raw(&bad_ordinal).unwrap();
        let error = crate::decode_module(&wire).unwrap_err();
        assert!(
            matches!(
                error,
                CodecError::MalformedStructuralFoundation("invalid canonical service schema")
            ),
            "{error}"
        );
        Arc::make_mut(&mut module.interfaces.service_schemas[0].surface).methods[0].has_result =
            true;
        assert!(module.service_schema(declaration, application).is_err());
    }

    #[test]
    fn obsolete_two_case_read_intrinsic_is_refused_in_both_directions() {
        let meaning = TerminalSealedNativeIntrinsic::Hosted(HostedOperation::ConsoleReadByte);
        assert!(matches!(
            SealedIntrinsic::write(&mut Writer::default(), &meaning),
            Err(CodecError::InvalidTag(
                "retired hosted byte-read intrinsic",
                3
            ))
        ));
        let mut reader = Reader::new(&[1, 3]);
        assert!(matches!(
            SealedIntrinsic::read(&mut reader),
            Err(CodecError::InvalidTag("HostedOperation", 3))
        ));
    }

    #[test]
    fn sealed_native_meaning_survives_transport() {
        for meaning in [
            TerminalSealedNativeIntrinsic::Hosted(HostedOperation::ConsoleWriteByte),
            TerminalSealedNativeIntrinsic::Hosted(HostedOperation::ProcessExit),
            TerminalSealedNativeIntrinsic::FixedImage(
                FixedImageOperation::ProgramImageRetainedSuffixStart,
            ),
        ] {
            let mut writer = Writer::default();
            SealedIntrinsic::write(&mut writer, &meaning).unwrap();
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(SealedIntrinsic::read(&mut reader).unwrap(), meaning);
            assert_eq!(reader.remaining(), 0);
        }
        assert!(matches!(
            SealedIntrinsic::read(&mut Reader::new(&[2, 1])),
            Err(CodecError::InvalidTag("FixedImageOperation", 1))
        ));
    }
}
