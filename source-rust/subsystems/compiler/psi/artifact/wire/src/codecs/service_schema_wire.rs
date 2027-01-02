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
}

// Keep the same field order for the logical commitment and the artifact.
// Only the latter can borrow the enclosing service name. The package always
// belongs to the method, including when its name equals the service name.
macro_rules! method_fields {
    ($($field:ident: $kind:ty,)*) => {
        fn write_method(
            writer: &mut Writer,
            method: &ServiceMethod,
            enclosing: &str,
        ) -> Result<(), CodecError> {
            let ServiceMethod { completion, name, requirement_owner, $($field,)* } = method;
            if requirement_owner.is_empty() {
                return Err(CodecError::MalformedStructuralFoundation("empty service method owner"));
            }
            Completion::write(writer, completion)?;
            Text::write(writer, name)?;
            if requirement_owner.as_ref() == enclosing {
                writer.u32(0);
            } else {
                Text::write(writer, requirement_owner)?;
            }
            $(<$kind as Field<_>>::write(writer, $field)?;)*
            Ok(())
        }

        fn read_method(
            reader: &mut Reader<'_>,
            enclosing: &str,
            account: &mut crate::LoadAccount,
        ) -> Result<ServiceMethod, CodecError> {
            let completion = Completion::read(reader)?;
            let name = Text::read(reader)?;
            let literal: Box<str> = Text::read(reader)?;
            let requirement_owner = if literal.is_empty() {
                if enclosing.is_empty() {
                    return Err(CodecError::MalformedStructuralFoundation("absent service method owner"));
                }
                account.charge_bytes("restore service method owner", enclosing.len())?;
                Box::from(enclosing)
            } else if literal.as_ref() == enclosing {
                return Err(CodecError::NonCanonicalOrder("repeated service method owner"));
            } else {
                literal
            };
            Ok(ServiceMethod {
                completion,
                name,
                requirement_owner,
                $($field: <$kind as Field<_>>::read(reader)?,)*
            })
        }
    };
}

method_fields! {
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

pub(crate) struct Schemas;

// Surface equality resolves local names and deliberately ignores their order.
// Sharing a wire definition must preserve even unused slots and their indices.
fn same_definition(left: &ServiceSurface, right: &ServiceSurface) -> bool {
    let ServiceSurface {
        trait_name,
        identities,
        trait_package_identity,
        receiver_applications,
        methods,
    } = left;
    *trait_name == right.trait_name
        && *trait_package_identity == right.trait_package_identity
        && identities == &right.identities
        && receiver_applications == &right.receiver_applications
        && methods == &right.methods
}

impl Schemas {
    pub(crate) fn write(
        writer: &mut Writer,
        rows: &[TerminalServiceSchema],
        layout: Layout,
    ) -> Result<(), CodecError> {
        writer.len("service schemas", rows.len())?;
        for (index, row) in rows.iter().enumerate() {
            let TerminalServiceSchema {
                declaration,
                application,
                surface,
            } = row;
            Index::write(writer, declaration)?;
            Index::write(writer, application)?;
            if matches!(layout, Layout::Artifact) {
                if !surface.trait_name.is_valid() {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "absent service trait",
                    ));
                }
                if let Some(owner) = rows[..index].iter().position(|prior| {
                    Arc::ptr_eq(surface, &prior.surface) || same_definition(surface, &prior.surface)
                }) {
                    writer.u32(0);
                    writer.len("service definition row", owner)?;
                    continue;
                }
            }
            let ServiceSurface {
                trait_name,
                identities,
                trait_package_identity,
                receiver_applications,
                methods,
            } = surface.as_ref();
            ProviderIdentity::write(writer, trait_name)?;
            Identities::write(writer, identities)?;
            BoundaryPackage::write(writer, trait_package_identity)?;
            List::<Receiver>::write(writer, receiver_applications)?;
            writer.len("service methods", methods.len())?;
            let enclosing = match layout {
                Layout::Artifact => identities.text(*trait_name),
                Layout::Commitment => "",
            };
            for method in methods {
                write_method(writer, method, enclosing)?;
            }
        }
        Ok(())
    }

    pub(crate) fn read(
        reader: &mut Reader<'_>,
        account: &mut crate::LoadAccount,
    ) -> Result<Vec<TerminalServiceSchema>, CodecError> {
        let count = bounded_count(reader, 16)?;
        let mut schemas: Vec<TerminalServiceSchema> = Vec::with_capacity(count);
        // Borrow the original bytes. Empty spans mark references, never targets.
        let mut definitions: Vec<(&[u8], u64)> = Vec::with_capacity(count);
        for _ in 0..count {
            let declaration = Index::read(reader)?;
            let application = Index::read(reader)?;
            let start = reader.remaining_slice();
            let trait_name = ProviderIdentity::read(reader)?;
            if !trait_name.is_valid() {
                let owner = reader.u32()? as usize;
                if owner >= schemas.len() || definitions[owner].0.is_empty() {
                    return Err(CodecError::NonCanonicalOrder(
                        "service definition reference",
                    ));
                }
                // Following phases still visit every logical surface, including
                // the enclosing names restored in the defining row.
                account.charge("shared service definition", definitions[owner].1)?;
                schemas.push(TerminalServiceSchema {
                    declaration,
                    application,
                    surface: Arc::clone(&schemas[owner].surface),
                });
                definitions.push((&[], 0));
                continue;
            }
            let identities = Identities::read(reader)?;
            let trait_package_identity = BoundaryPackage::read(reader)?;
            let receiver_applications = List::<Receiver>::read(reader)?;
            let restored_before = account.used();
            let enclosing = identities.text(trait_name);
            let method_count = bounded_count(reader, 54)?;
            let mut methods = Vec::with_capacity(method_count);
            for _ in 0..method_count {
                methods.push(read_method(reader, enclosing, account)?);
            }
            let bytes = &start[..start.len() - reader.remaining()];
            let restored = account.used() - restored_before;
            definitions.push((bytes, restored.saturating_add(bytes.len() as u64)));
            schemas.push(TerminalServiceSchema {
                declaration,
                application,
                surface: Arc::new(ServiceSurface {
                    trait_name,
                    identities,
                    trait_package_identity,
                    receiver_applications,
                    methods,
                }),
            });
        }
        definitions.retain(|(bytes, _)| !bytes.is_empty());
        definitions.sort_unstable();
        if definitions.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(CodecError::NonCanonicalOrder("repeated service definition"));
        }
        Ok(schemas)
    }
}

pub(crate) enum Layout {
    Artifact,
    Commitment,
}

wire_record! {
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
    fn service_owner_is_a_name_reference_not_a_package_or_authority() {
        let local = ServiceMethod {
            requirement_owner: "Service".into(),
            requirement_owner_package_identity:
                semantic_vocabulary::PackageKeyIdentity::from_digest([17; 32]),
            ..ServiceMethod::default()
        };
        let mut inherited = local.clone();
        inherited.requirement_owner = "Parent".into();
        let mut writer = Writer::default();
        write_method(&mut writer, &local, "Service").unwrap();
        write_method(&mut writer, &inherited, "Service").unwrap();
        let bytes = writer.finish();
        let mut account = crate::LoadAccount::open(
            crate::PsiLoadLimits {
                work_units: 7,
                ..Default::default()
            },
            bytes.len(),
        )
        .unwrap();
        let mut reader = Reader::new(&bytes);
        assert_eq!(
            read_method(&mut reader, "Service", &mut account).unwrap(),
            local
        );
        assert_eq!(account.used(), 7);
        assert_eq!(
            read_method(&mut reader, "Service", &mut account).unwrap(),
            inherited
        );
        assert_eq!(reader.remaining(), 0);
        assert!(matches!(
            read_method(&mut Reader::new(&bytes), "Service", &mut account),
            Err(CodecError::LoadWorkExhausted { .. })
        ));
        assert!(matches!(
            read_method(&mut Reader::new(&bytes), "", &mut account),
            Err(CodecError::MalformedStructuralFoundation(_))
        ));

        let mut writer = Writer::default();
        write_method(&mut writer, &local, "").unwrap();
        let literal = writer.finish();
        assert!(matches!(
            read_method(&mut Reader::new(&literal), "Service", &mut account),
            Err(CodecError::NonCanonicalOrder(_))
        ));
        assert!(
            write_method(&mut Writer::default(), &ServiceMethod::default(), "Service").is_err()
        );
    }

    #[test]
    fn service_definitions_share_only_exact_surfaces_and_keep_their_keys() {
        let mut identities = ProviderIdentityTable::default();
        let trait_name = identities.intern("Surface");
        let mut names = TerminalIdentityTableBuilder::default();
        let first = TerminalServiceSchema {
            declaration: names.intern("first"),
            application: names.intern("application"),
            surface: Arc::new(ServiceSurface {
                trait_name,
                identities,
                ..Default::default()
            }),
        };
        let mut different = first.clone();
        different.declaration = names.intern("different");
        Arc::make_mut(&mut different.surface)
            .identities
            .intern("unused");
        // Semantic equality alone does not preserve the local ID space.
        assert_eq!(first.surface, different.surface);
        let other = TerminalServiceSchema {
            declaration: names.intern("other"),
            application: names.intern("another"),
            surface: Arc::new((*first.surface).clone()),
        };
        let encode = |rows: &[TerminalServiceSchema], layout| {
            let mut writer = Writer::default();
            Schemas::write(&mut writer, rows, layout).unwrap();
            writer.finish()
        };
        let decode = |bytes: &[u8]| {
            let mut account = crate::LoadAccount::open(Default::default(), bytes.len()).unwrap();
            let mut reader = Reader::new(bytes);
            let rows = Schemas::read(&mut reader, &mut account)?;
            assert_eq!(reader.remaining(), 0);
            Ok::<_, CodecError>(rows)
        };
        let rows = [first, different, other];
        let mut bytes = encode(&rows, Layout::Artifact);
        let inline = encode(&rows, Layout::Commitment);
        assert_eq!(bytes.len(), encode(&rows[..2], Layout::Artifact).len() + 16);
        let mut limited = crate::LoadAccount::open(
            crate::PsiLoadLimits {
                work_units: 0,
                ..Default::default()
            },
            bytes.len(),
        )
        .unwrap();
        assert!(matches!(
            Schemas::read(&mut Reader::new(&bytes), &mut limited),
            Err(CodecError::LoadWorkExhausted { .. })
        ));
        let loaded = decode(&bytes).unwrap();
        assert_eq!(loaded.as_slice(), rows);
        assert!(Arc::ptr_eq(&loaded[0].surface, &loaded[2].surface));
        assert_eq!(loaded[1].surface.identities, rows[1].surface.identities);
        assert_eq!(encode(&loaded, Layout::Commitment), inline);
        assert!(matches!(
            decode(&inline),
            Err(CodecError::NonCanonicalOrder(_))
        ));
        assert!(decode(&bytes[..bytes.len() - 1]).is_err());
        let reference = bytes.len() - 4;
        for invalid in [2u32, 3, u32::MAX] {
            bytes[reference..].copy_from_slice(&invalid.to_le_bytes());
            assert!(matches!(
                decode(&bytes),
                Err(CodecError::NonCanonicalOrder(_))
            ));
        }
        bytes[reference..].fill(0);
        bytes[0] = 4;
        bytes.extend_from_within(reference - 12..);
        let last = bytes.len() - 4;
        bytes[last] = 2;
        assert!(matches!(
            decode(&bytes),
            Err(CodecError::NonCanonicalOrder(_))
        ));
    }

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
        Schemas::write(&mut writer, std::slice::from_ref(&schema), Layout::Artifact).unwrap();
        EntryContract::write(&mut writer, &entry).unwrap();
        ProviderSelection::write(&mut writer, &selection).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        let mut account = crate::LoadAccount::open(Default::default(), bytes.len()).unwrap();
        let decoded = Schemas::read(&mut reader, &mut account)
            .unwrap()
            .pop()
            .unwrap();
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
