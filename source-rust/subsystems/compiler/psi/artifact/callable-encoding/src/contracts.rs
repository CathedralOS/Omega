// Wire codecs for checked `MachineContract` records, runtime domain memberships, termination promises, and erased proof formals.

use crate::signatures::{
    ArgumentSubstitution, Claim, Declaration, MachineParameterKind as ParameterKind, MachineResult,
};
use crate::{
    CodecError,
    fields::*,
    wire::{Reader, Writer, bounded_count},
};
use semantic_vocabulary::Termination as TerminationPromise;
use terminal_psi::{
    ContractClause, ErasedProofFormal, MachineContract, OutcomeSpecificEnsure,
    OutcomeSpecificEvidence, OutcomeSpecificGuard, ProofFormalSource, RuntimeDomainMembership,
    TerminalIdentityIndex,
};
type CrashRoutes = List<psi_declaration_encoding::crash_routes::Bucket>;
pub struct Contract;
impl Field<MachineContract> for Contract {
    fn write(writer: &mut Writer, value: &MachineContract) -> Result<(), CodecError> {
        Self::write_with_declaration(writer, value, None)
    }

    fn read(reader: &mut Reader<'_>) -> Result<MachineContract, CodecError> {
        Self::read_with_declaration(reader, None)
    }
}

impl Contract {
    /// Only physical machine rows have a corresponding proof-scope slot.
    /// Digest and stand-alone contracts always include the full declaration.
    pub fn write_with_declaration(
        writer: &mut Writer,
        value: &MachineContract,
        shared: Option<&terminal_psi::CheckedMachineDeclaration>,
    ) -> Result<(), CodecError> {
        let MachineContract {
            id,
            declaration,
            selected_application,
            parameters,
            parameter_order,
            structural_parameters,
            result,
            result_lifetimes,
            entry_claims,
            declared_service_reach,
            declared_synchronous_entries,
            declared_crash_routes,
            declared_suspension,
            declared_blocking,
            declared_must_suspend,
            declared_must_block,
            declared_must_crash,
            published_may_suspend,
            published_may_block,
            closed_reach_application,
            published_service_ceiling,
            published_synchronous_entries,
            published_writes,
            termination,
            content_entry_claims,
            crash_routes,
            erased_scalar_formals,
            erased_proof_formals,
            membership_requires,
            membership_ensures,
            termination_premises,
            requires,
            source_checked_requires,
            ensures,
            outcome_specific_ensures,
        } = value;
        Id::write(writer, id)?;
        if shared.is_some() && declaration.as_ref() == shared {
            writer.u8(2);
        } else {
            Optional::<MachineDeclaration>::write(writer, declaration)?;
        }
        Optional::<crate::signatures::Dispatch>::write(
            writer,
            &selected_application.as_ref().cloned(),
        )?;
        List::<Declaration>::write(writer, parameters)?;
        List::<ParameterKind>::write(writer, parameter_order)?;
        List::<crate::signatures::StructuralParameter>::write(writer, structural_parameters)?;
        MachineResult::write(writer, result)?;
        Optional::<List<crate::signatures::ResultLifetime>>::write(writer, result_lifetimes)?;
        List::<Claim>::write(writer, entry_claims)?;
        Optional::<Ids>::write(writer, declared_service_reach)?;
        Optional::<Ids>::write(writer, declared_synchronous_entries)?;
        Optional::<CrashRoutes>::write(writer, declared_crash_routes)?;
        Optional::<Flag>::write(writer, declared_suspension)?;
        Optional::<Flag>::write(writer, declared_blocking)?;
        Flag::write(writer, declared_must_suspend)?;
        Flag::write(writer, declared_must_block)?;
        Flag::write(writer, declared_must_crash)?;
        Flag::write(writer, published_may_suspend)?;
        Flag::write(writer, published_may_block)?;
        ReachApplication::write(writer, &closed_reach_application.as_ref().cloned())?;
        Ids::write(writer, published_service_ceiling)?;
        Ids::write(writer, published_synchronous_entries)?;
        Optional::<List<(U32, Ids)>>::write(writer, published_writes)?;
        Termination::write(writer, termination)?;
        List::<psi_declaration_encoding::terms::content::EntryClaim>::write(
            writer,
            content_entry_claims,
        )?;
        CrashRoutes::write(writer, crash_routes)?;
        List::<Declaration>::write(writer, erased_scalar_formals)?;
        ProofFormals::write(writer, erased_proof_formals)?;
        List::<Membership>::write(writer, membership_requires)?;
        List::<Membership>::write(writer, membership_ensures)?;
        List::<Membership>::write(writer, termination_premises)?;
        List::<Proposition>::write(writer, requires)?;
        List::<Proposition>::write(writer, source_checked_requires)?;
        List::<Clause>::write(writer, ensures)?;
        List::<OutcomeEnsure>::write(writer, outcome_specific_ensures)
    }

    pub fn read_with_declaration(
        reader: &mut Reader<'_>,
        shared: Option<&terminal_psi::CheckedMachineDeclaration>,
    ) -> Result<MachineContract, CodecError> {
        let id = Id::read(reader)?;
        let declaration = match reader.u8()? {
            0 => None,
            1 => {
                let row = MachineDeclaration::read(reader)?;
                if shared == Some(&row) {
                    return Err(CodecError::NonCanonicalEncoding);
                }
                Some(row)
            }
            2 => Some(shared.ok_or(CodecError::NonCanonicalEncoding)?.clone()),
            _ => return Err(CodecError::NonCanonicalEncoding),
        };
        let selected_application = Optional::<crate::signatures::Dispatch>::read(reader)?;
        let parameters = List::<Declaration>::read(reader)?;
        let parameter_order = List::<ParameterKind>::read(reader)?;
        let structural_parameters = List::<crate::signatures::StructuralParameter>::read(reader)?;
        let result = MachineResult::read(reader)?;
        let result_lifetimes = Optional::<List<crate::signatures::ResultLifetime>>::read(reader)?;
        let (
            entry_claims,
            declared_service_reach,
            declared_synchronous_entries,
            declared_crash_routes,
            declared_suspension,
            declared_blocking,
            declared_must_suspend,
            declared_must_block,
            declared_must_crash,
            published_may_suspend,
            published_may_block,
            closed_reach_application,
        ) = if reader.consume_zeros::<15>() {
            (
                Vec::new(),
                None,
                None,
                None,
                None,
                None,
                false,
                false,
                false,
                false,
                false,
                None,
            )
        } else {
            (
                List::<Claim>::read(reader)?,
                Optional::<Ids>::read(reader)?,
                Optional::<Ids>::read(reader)?,
                Optional::<CrashRoutes>::read(reader)?,
                Optional::<Flag>::read(reader)?,
                Optional::<Flag>::read(reader)?,
                Flag::read(reader)?,
                Flag::read(reader)?,
                Flag::read(reader)?,
                Flag::read(reader)?,
                Flag::read(reader)?,
                ReachApplication::read(reader)?,
            )
        };
        let (published_service_ceiling, published_synchronous_entries, published_writes) =
            if reader.consume_zeros::<9>() {
                (Vec::new(), Vec::new(), None)
            } else {
                (
                    Ids::read(reader)?,
                    Ids::read(reader)?,
                    Optional::<List<(U32, Ids)>>::read(reader)?,
                )
            };
        let termination = Termination::read(reader)?;
        let (
            content_entry_claims,
            crash_routes,
            erased_scalar_formals,
            erased_proof_formals,
            membership_requires,
            membership_ensures,
            termination_premises,
            requires,
            source_checked_requires,
            ensures,
            outcome_specific_ensures,
        ) = if reader.consume_zeros::<44>() {
            (
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )
        } else {
            let (
                content_entry_claims,
                crash_routes,
                erased_scalar_formals,
                erased_proof_formals,
                membership_requires,
                membership_ensures,
                termination_premises,
            ) = if reader.consume_zeros::<28>() {
                (
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                )
            } else {
                (
                    List::<psi_declaration_encoding::terms::content::EntryClaim>::read(reader)?,
                    CrashRoutes::read(reader)?,
                    List::<Declaration>::read(reader)?,
                    ProofFormals::read(reader)?,
                    List::<Membership>::read(reader)?,
                    List::<Membership>::read(reader)?,
                    List::<Membership>::read(reader)?,
                )
            };
            let (requires, source_checked_requires, ensures, outcome_specific_ensures) =
                if reader.consume_zeros::<16>() {
                    (Vec::new(), Vec::new(), Vec::new(), Vec::new())
                } else {
                    (
                        List::<Proposition>::read(reader)?,
                        List::<Proposition>::read(reader)?,
                        List::<Clause>::read(reader)?,
                        List::<OutcomeEnsure>::read(reader)?,
                    )
                };
            (
                content_entry_claims,
                crash_routes,
                erased_scalar_formals,
                erased_proof_formals,
                membership_requires,
                membership_ensures,
                termination_premises,
                requires,
                source_checked_requires,
                ensures,
                outcome_specific_ensures,
            )
        };
        Ok(MachineContract {
            id,
            declaration,
            selected_application,
            parameters,
            parameter_order,
            structural_parameters,
            result,
            result_lifetimes,
            entry_claims,
            declared_service_reach,
            declared_synchronous_entries,
            declared_crash_routes,
            declared_suspension,
            declared_blocking,
            declared_must_suspend,
            declared_must_block,
            declared_must_crash,
            published_may_suspend,
            published_may_block,
            closed_reach_application: closed_reach_application.into(),
            published_service_ceiling,
            published_synchronous_entries,
            published_writes,
            termination,
            content_entry_claims,
            crash_routes,
            erased_scalar_formals,
            erased_proof_formals,
            membership_requires,
            membership_ensures,
            termination_premises,
            requires,
            source_checked_requires,
            ensures,
            outcome_specific_ensures,
        })
    }
}

wire_record! {
    Clause: ContractClause { obligation: Id, proposition: Proposition }
    OutcomeEnsure: OutcomeSpecificEnsure {
        guard: Guard,
        position: U32,
        obligation: Id,
        proposition: Proposition,
        evidence: Optional<Evidence>,
    }
    Guard: OutcomeSpecificGuard { result_type: Id, result_case: Id }
    Evidence: OutcomeSpecificEvidence {
        term: Id,
        output_field: Text,
        argument_subjects: List<ArgumentSubstitution>,
    }
}
wire_enum! {
    Membership: RuntimeDomainMembership, "RuntimeDomainMembership" {
        1 => Scalar { subject: RuntimeScalarTerm, domain: Id },
        2 => Structural {
            root: Id, path: psi_declaration_encoding::structural_fields::FieldPath, version: psi_declaration_encoding::terms::content::PlaceVersion, domain: Id
        },
    }
    Termination: TerminationPromise, "termination guarantee" {
        0 => NoGuarantee,
        1 => Terminates,
    }
}
// Fixed 9-byte wire entry per formal: 1-byte source kind tag (`1` = value, `2` = generic),
// 4-byte LE parameter position, and 4-byte LE non-absent `TerminalIdentityIndex`.
pub fn encode_proof_formals(
    writer: &mut Writer,
    formals: &[ErasedProofFormal],
) -> Result<(), CodecError> {
    writer.reserve(4usize.saturating_add(formals.len().saturating_mul(9)));
    writer.len("erased proof formals", formals.len())?;
    for formal in formals {
        match formal.source {
            ProofFormalSource::ValueParameter(position) => {
                writer.u8(1);
                writer.u32(position);
            }
            ProofFormalSource::GenericParameter(position) => {
                writer.u8(2);
                writer.u32(position);
            }
        }
        writer.u32(formal.type_identity.0);
    }
    Ok(())
}

pub fn decode_proof_formals(reader: &mut Reader<'_>) -> Result<Vec<ErasedProofFormal>, CodecError> {
    let count = bounded_count(reader, 9)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let raw_bytes = reader.take(count * 9)?;
    let mut formals = Vec::new();
    formals
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong("erased proof formals"))?;
    for chunk in raw_bytes.as_chunks::<9>().0 {
        let position = u32::from_le_bytes([chunk[1], chunk[2], chunk[3], chunk[4]]);
        let source = match chunk[0] {
            1 => ProofFormalSource::ValueParameter(position),
            2 => ProofFormalSource::GenericParameter(position),
            tag => return Err(CodecError::InvalidTag("erased proof formal source", tag)),
        };
        let type_identity =
            TerminalIdentityIndex(u32::from_le_bytes([chunk[5], chunk[6], chunk[7], chunk[8]]));
        if type_identity.is_absent() {
            return Err(CodecError::MalformedStructuralFoundation(
                "empty erased proof formal type",
            ));
        }
        formals.push(ErasedProofFormal {
            source,
            type_identity,
        });
    }
    Ok(formals)
}

delegated_fields! {
    MachineDeclaration: terminal_psi::CheckedMachineDeclaration
        => crate::machine_declarations::encode, crate::machine_declarations::decode;
    RuntimeScalarTerm: semantic_vocabulary::ScalarTerm
        => psi_declaration_encoding::terms::scalar::encode_scalar_term,
           psi_declaration_encoding::terms::scalar::decode_scalar_term;
    ProofFormals: Vec<ErasedProofFormal> => encode_proof_formals, decode_proof_formals;
}

pub struct ReachApplication;
impl Field<Option<terminal_psi::ClosedReachApplication>> for ReachApplication {
    fn write(
        writer: &mut Writer,
        value: &Option<terminal_psi::ClosedReachApplication>,
    ) -> Result<(), CodecError> {
        crate::reach::encode(writer, value.as_ref())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<Option<terminal_psi::ClosedReachApplication>, CodecError> {
        crate::reach::decode(reader)
    }
}

#[cfg(test)]
mod proof_formal_sources {
    use super::*;

    #[test]
    fn ordinary_and_generic_parameter_positions_remain_distinct() {
        let formals = vec![
            ErasedProofFormal {
                source: ProofFormalSource::ValueParameter(0),
                type_identity: TerminalIdentityIndex(1),
            },
            ErasedProofFormal {
                source: ProofFormalSource::GenericParameter(0),
                type_identity: TerminalIdentityIndex(1),
            },
        ];
        let mut writer = Writer::default();
        encode_proof_formals(&mut writer, &formals).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        assert_eq!(decode_proof_formals(&mut reader).unwrap(), formals);
        assert_eq!(reader.remaining(), 0);
        assert_ne!(formals[0].source, formals[1].source);
    }

    #[test]
    fn an_unknown_source_kind_cannot_become_an_ordinary_parameter() {
        let mut writer = Writer::default();
        writer.len("erased proof formals", 1).unwrap();
        writer.u8(3);
        writer.u32(0);
        writer.u32(1);
        let bytes = writer.finish();
        let refusal = decode_proof_formals(&mut Reader::new(&bytes));
        assert!(matches!(
            refusal,
            Err(CodecError::InvalidTag("erased proof formal source", 3))
        ));
    }
}
