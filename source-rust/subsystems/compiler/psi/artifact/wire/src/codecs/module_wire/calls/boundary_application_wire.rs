use super::super::super::super::CodecError;
use super::super::super::super::wire::{Reader, Writer, decode_counted};
use super::super::super::super::wire_fields::{
    BoundaryPackage, Field, Index, MachineDeclaration, Optional, Text,
};
use terminal_psi::{
    BoundaryApplication, BoundaryApplicationArgument, BoundaryApplicationCandidate,
    BoundaryOperatorRequirement, BoundaryTypeIdentity, NominalDeclarationIdentity,
    TerminalBoundaryApplicationDemand, TerminalIdentityIndex,
};

pub(crate) fn encode_demand(
    writer: &mut Writer,
    demand: &TerminalBoundaryApplicationDemand,
) -> Result<(), CodecError> {
    writer.id(demand.terminal_operation());
    encode_requirement(writer, demand.requirement())?;
    encode_application(writer, demand.application())
}

pub(crate) fn decode_demand(
    reader: &mut Reader<'_>,
) -> Result<TerminalBoundaryApplicationDemand, CodecError> {
    Ok(TerminalBoundaryApplicationDemand::new(
        reader.id("OperationId")?,
        decode_requirement(reader)?,
        decode_application(reader)?,
    ))
}

pub(crate) fn encode_requirement(
    writer: &mut Writer,
    requirement: &BoundaryOperatorRequirement,
) -> Result<(), CodecError> {
    writer.u32(requirement.declaration().identity().0);
    writer.string("boundary requirement overload", requirement.overload())?;
    BoundaryPackage::write(writer, &requirement.package())
}

pub(crate) fn decode_requirement(
    reader: &mut Reader<'_>,
) -> Result<BoundaryOperatorRequirement, CodecError> {
    let declaration = NominalDeclarationIdentity::new(TerminalIdentityIndex(reader.u32()?));
    BoundaryOperatorRequirement::new(
        declaration,
        reader.string("boundary requirement overload")?,
        BoundaryPackage::read(reader)?,
    )
    .map_err(CodecError::MalformedStructuralFoundation)
}

fn encode_application(
    writer: &mut Writer,
    application: &BoundaryApplication,
) -> Result<(), CodecError> {
    writer.len(
        "boundary application arguments",
        application.arguments().len(),
    )?;
    for argument in application.arguments() {
        match argument {
            BoundaryApplicationArgument::Type {
                binder_ordinal,
                type_identity,
            } => {
                writer.u8(1);
                writer.u32(*binder_ordinal);
                writer.u32(type_identity.identity().0);
            }
            BoundaryApplicationArgument::Const {
                binder_ordinal,
                declared_carrier,
                value_type,
                value_encoding,
            } => {
                writer.u8(2);
                writer.u32(*binder_ordinal);
                writer.u32(declared_carrier.identity().0);
                writer.string("boundary const value type", value_type)?;
                writer.string("boundary const value", value_encoding)?;
            }
        }
    }
    Ok(())
}

fn decode_application(reader: &mut Reader<'_>) -> Result<BoundaryApplication, CodecError> {
    let arguments = decode_counted(reader, |reader| {
        let tag = reader.u8()?;
        let ordinal = reader.u32()?;
        match tag {
            1 => Ok(BoundaryApplicationArgument::type_argument(
                ordinal,
                BoundaryTypeIdentity::new(TerminalIdentityIndex(reader.u32()?)),
            )),
            2 => BoundaryApplicationArgument::const_argument(
                ordinal,
                BoundaryTypeIdentity::new(TerminalIdentityIndex(reader.u32()?)),
                reader.string("boundary const value type")?,
                reader.string("boundary const value")?,
            )
            .map_err(CodecError::MalformedStructuralFoundation),
            tag => Err(CodecError::InvalidTag("BoundaryApplicationArgument", tag)),
        }
    })?;
    if arguments.is_empty() {
        Ok(BoundaryApplication::Empty)
    } else {
        BoundaryApplication::exact(arguments).map_err(CodecError::MalformedStructuralFoundation)
    }
}

pub(crate) fn encode_candidate(
    writer: &mut Writer,
    candidate: &BoundaryApplicationCandidate,
) -> Result<(), CodecError> {
    encode_requirement(writer, &candidate.requirement)?;
    encode_application(writer, &candidate.application)?;
    Index::write(writer, &candidate.selection_identity)?;
    BoundaryPackage::write(writer, &candidate.selection_package)?;
    Optional::<Text>::write(writer, &candidate.target)?;
    MachineDeclaration::write(writer, &candidate.body)
}

pub(crate) fn decode_candidate(
    reader: &mut Reader<'_>,
) -> Result<BoundaryApplicationCandidate, CodecError> {
    let requirement = decode_requirement(reader)?;
    let application = decode_application(reader)?;
    let selection_identity = Index::read(reader)?;
    let selection_package = BoundaryPackage::read(reader)?;
    let target = Optional::<Text>::read(reader)?;
    let body = MachineDeclaration::read(reader)?;
    if selection_identity.is_absent() || target.as_ref().is_some_and(String::is_empty) {
        return Err(CodecError::MalformedStructuralFoundation(
            "empty boundary candidate identity or commitment",
        ));
    }
    Ok(BoundaryApplicationCandidate {
        requirement,
        application,
        selection_identity,
        selection_package,
        target,
        body,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::OperationId;

    #[test]
    fn boundary_demand_wire_round_trip_and_truncation() {
        let applications = [
            BoundaryApplication::Empty,
            BoundaryApplication::exact(vec![
                BoundaryApplicationArgument::type_argument(
                    0,
                    BoundaryTypeIdentity::new(TerminalIdentityIndex(1)),
                ),
                BoundaryApplicationArgument::const_argument(
                    1,
                    BoundaryTypeIdentity::new(TerminalIdentityIndex(2)),
                    "u64".into(),
                    "integer(u64,4)".into(),
                )
                .unwrap(),
            ])
            .unwrap(),
        ];
        for application in applications {
            let demand = TerminalBoundaryApplicationDemand::new(
                OperationId::new(1).unwrap(),
                BoundaryOperatorRequirement::new(
                    NominalDeclarationIdentity::new(TerminalIdentityIndex(3)),
                    "operator::compare(Element,Element)->bool".into(),
                    None,
                )
                .unwrap(),
                application,
            );
            let mut writer = Writer::default();
            encode_demand(&mut writer, &demand).unwrap();
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(decode_demand(&mut reader).unwrap(), demand);
            assert_eq!(reader.remaining(), 0);
            for end in 0..bytes.len() {
                assert!(decode_demand(&mut Reader::new(&bytes[..end])).is_err());
            }
        }
    }

    #[test]
    fn boundary_demand_wire_rejects_noncanonical_binder_order() {
        let demand = TerminalBoundaryApplicationDemand::new(
            OperationId::new(1).unwrap(),
            BoundaryOperatorRequirement::new(
                NominalDeclarationIdentity::new(TerminalIdentityIndex(3)),
                "operator::compare".into(),
                None,
            )
            .unwrap(),
            BoundaryApplication::Exact(vec![BoundaryApplicationArgument::type_argument(
                1,
                BoundaryTypeIdentity::new(TerminalIdentityIndex(2)),
            )]),
        );
        let mut writer = Writer::default();
        encode_demand(&mut writer, &demand).unwrap();
        assert!(decode_demand(&mut Reader::new(&writer.finish())).is_err());
    }

    #[test]
    fn boundary_candidate_wire_preserves_owner_and_specialization() {
        let nominal = |name: &str| {
            NominalDeclarationIdentity::new(TerminalIdentityIndex(
                name.bytes()
                    .fold(1u32, |acc, b| acc.wrapping_mul(31).wrapping_add(b as u32)),
            ))
        };
        for specialization in [
            None,
            Some(terminal_psi::CheckedMachineSpecialization {
                capture: None,
                template_entry: nominal("owner::template::entry"),
                template: nominal("owner::template"),
                template_callable: TerminalIdentityIndex(8),
                template_semantic_declaration: TerminalIdentityIndex(9),
                commitment: [4; 32],
            }),
        ] {
            let candidate = terminal_psi::BoundaryApplicationCandidate {
                requirement: BoundaryOperatorRequirement::new(
                    nominal("owner::requirement"),
                    "operator::compare".into(),
                    semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]),
                )
                .unwrap(),
                application: BoundaryApplication::Empty,
                selection_identity: TerminalIdentityIndex(9),
                selection_package: semantic_vocabulary::PackageKeyIdentity::from_digest([2; 32]),
                target: Some("windows_x86_64".into()),
                body: terminal_psi::CheckedMachineDeclaration {
                    semantic_declaration: Default::default(),
                    parameter_types: Vec::new(),
                    callable: Default::default(),
                    result_type: Default::default(),
                    machine: nominal("owner::body"),
                    state: nominal("owner::entry"),
                    contract: [3; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization,
                },
            };
            let mut writer = Writer::default();
            encode_candidate(&mut writer, &candidate).unwrap();
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(decode_candidate(&mut reader).unwrap(), candidate);
            assert_eq!(reader.remaining(), 0);
            for end in 0..bytes.len() {
                assert!(decode_candidate(&mut Reader::new(&bytes[..end])).is_err());
            }
            let mut malformed = candidate;
            malformed.body.contract = [0; 32];
            let mut writer = Writer::default();
            assert!(encode_candidate(&mut writer, &malformed).is_err());
        }
    }
}
