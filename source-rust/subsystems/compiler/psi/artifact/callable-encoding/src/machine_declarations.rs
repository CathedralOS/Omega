// Encodes and decodes CheckedMachineDeclaration records, including optional
// specialization/capture metadata and hardware crypto-round tags.
use crate::CodecError;
use crate::wire::{Reader, Writer, bounded_count};
use terminal_psi::{
    CheckedCryptoRound, CheckedMachineDeclaration, CheckedMachineSpecialization,
    NominalDeclarationIdentity, TerminalIdentityIndex,
};

pub fn encode(writer: &mut Writer, body: &CheckedMachineDeclaration) -> Result<(), CodecError> {
    let contract = if writer.masks_declaration_contract() {
        &[1u8; 32]
    } else {
        &body.contract
    };
    validate_with_contract(body, contract)?;
    // Pre-reserve the exact encoded size in one grow: 59 fixed bytes (three
    // u32 identities, u32 param len, two u32 identities, 32-byte contract, two
    // booleans, extension bitmask), 4 bytes per parameter, 49 (or 117 with
    // 68-byte capture) for specialization, and 1 byte for crypto_round.
    let specialization_bytes = body
        .specialization
        .as_ref()
        .map_or(0usize, |specialization| {
            if specialization.capture.is_some() {
                117
            } else {
                49
            }
        });
    let total_bytes = 59usize
        .saturating_add(body.parameter_types.len().saturating_mul(4))
        .saturating_add(specialization_bytes)
        .saturating_add(usize::from(body.crypto_round.is_some()));
    writer.reserve(total_bytes);
    writer.u32(body.machine.identity().0);
    writer.u32(body.state.identity().0);
    writer.u32(body.semantic_declaration.0);
    writer.len("machine parameter identities", body.parameter_types.len())?;
    for identity in &body.parameter_types {
        writer.u32(identity.0);
    }
    writer.u32(body.callable.0);
    writer.u32(body.result_type.0);
    writer.bytes(contract);
    writer.boolean(body.published_may_suspend);
    writer.boolean(body.published_may_block);
    // Extension bitmask: bit 0 = specialization present, bit 1 = crypto_round
    // present; values > 3 are rejected on decode.
    writer
        .u8(u8::from(body.specialization.is_some()) | (u8::from(body.crypto_round.is_some()) << 1));
    if let Some(specialization) = &body.specialization {
        writer.u32(specialization.template.identity().0);
        writer.u32(specialization.template_entry.identity().0);
        writer.u32(specialization.template_callable.0);
        writer.u32(specialization.template_semantic_declaration.0);
        writer.bytes(&specialization.commitment);
        writer.boolean(specialization.capture.is_some());
        if let Some(capture) = &specialization.capture {
            writer.u32(capture.template_identity.0);
            writer.bytes(&capture.template_commitment);
            writer.bytes(&capture.specialization_commitment);
        }
    }
    if let Some(round) = body.crypto_round {
        writer.u8(round as u8);
    }
    Ok(())
}

pub fn decode(reader: &mut Reader<'_>) -> Result<CheckedMachineDeclaration, CodecError> {
    let machine = NominalDeclarationIdentity::new(TerminalIdentityIndex(reader.u32()?));
    let state = NominalDeclarationIdentity::new(TerminalIdentityIndex(reader.u32()?));
    let semantic_declaration = TerminalIdentityIndex(reader.u32()?);
    let parameter_count = bounded_count(reader, 4)?;
    let mut parameter_types = Vec::new();
    if parameter_count > 0 {
        let raw_bytes = reader.take(parameter_count * 4)?;
        parameter_types
            .try_reserve_exact(parameter_count)
            .map_err(|_| CodecError::CollectionTooLong("machine parameter identities"))?;
        for chunk in raw_bytes.as_chunks::<4>().0 {
            parameter_types.push(TerminalIdentityIndex(u32::from_le_bytes(*chunk)));
        }
    }
    let callable = TerminalIdentityIndex(reader.u32()?);
    let result_type = TerminalIdentityIndex(reader.u32()?);
    let contract = reader.array()?;
    let published_may_suspend = reader.boolean()?;
    let published_may_block = reader.boolean()?;
    let extensions = reader.u8()?;
    if extensions > 3 {
        return Err(CodecError::InvalidTag(
            "checked machine extensions",
            extensions,
        ));
    }
    let specialization = if extensions & 1 != 0 {
        Some(CheckedMachineSpecialization {
            template: NominalDeclarationIdentity::new(TerminalIdentityIndex(reader.u32()?)),
            template_entry: NominalDeclarationIdentity::new(TerminalIdentityIndex(reader.u32()?)),
            template_callable: TerminalIdentityIndex(reader.u32()?),
            template_semantic_declaration: TerminalIdentityIndex(reader.u32()?),
            commitment: reader.array()?,
            capture: if reader.boolean()? {
                Some(terminal_psi::CheckedMachineCapture {
                    template_identity: TerminalIdentityIndex(reader.u32()?),
                    template_commitment: reader.array()?,
                    specialization_commitment: reader.array()?,
                })
            } else {
                None
            },
        })
    } else {
        None
    };
    // @Volatile: numeric tags 1..=7 must stay in sync with CheckedCryptoRound's
    // discriminant values in terminal_psi (encoded as `round as u8` above).
    let crypto_round = if extensions & 2 != 0 {
        let round = match reader.u8()? {
            1 => CheckedCryptoRound::AesEncrypt,
            2 => CheckedCryptoRound::AesEncryptLast,
            3 => CheckedCryptoRound::AesDecrypt,
            4 => CheckedCryptoRound::AesDecryptLast,
            5 => CheckedCryptoRound::Sha256Rounds2,
            6 => CheckedCryptoRound::Sha256Message1,
            7 => CheckedCryptoRound::Sha256Message2,
            tag => return Err(CodecError::InvalidTag("checked crypto round", tag)),
        };
        Some(round)
    } else {
        None
    };
    let body = CheckedMachineDeclaration {
        crypto_round,
        machine,
        state,
        semantic_declaration,
        parameter_types,
        callable,
        result_type,
        contract,
        published_may_suspend,
        published_may_block,
        specialization,
    };
    validate(&body)?;
    Ok(body)
}

// Both encode and decode call validate so all-zero 32-byte commitments and
// absent template indices fail closed at the wire boundary.
fn validate(body: &CheckedMachineDeclaration) -> Result<(), CodecError> {
    validate_with_contract(body, &body.contract)
}

fn validate_with_contract(
    body: &CheckedMachineDeclaration,
    contract: &[u8; 32],
) -> Result<(), CodecError> {
    if *contract == [0; 32]
        || body.specialization.as_ref().is_some_and(|row| {
            row.commitment == [0; 32]
                || row.template_entry.identity().is_absent()
                || row.template_callable.is_absent()
                || row.template_semantic_declaration.is_absent()
                || row.capture.as_ref().is_some_and(|capture| {
                    capture.template_identity.is_absent()
                        || capture.template_commitment == [0; 32]
                        || capture.specialization_commitment == [0; 32]
                })
        })
    {
        return Err(CodecError::MalformedStructuralFoundation(
            "empty checked machine commitment",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn machine_declaration_round_trips_parameters_and_crypto_round_extensions() {
        let declaration = CheckedMachineDeclaration {
            crypto_round: Some(CheckedCryptoRound::Sha256Rounds2),
            machine: NominalDeclarationIdentity::new(TerminalIdentityIndex(10)),
            state: NominalDeclarationIdentity::new(TerminalIdentityIndex(11)),
            semantic_declaration: TerminalIdentityIndex(12),
            parameter_types: vec![TerminalIdentityIndex(100), TerminalIdentityIndex(200)],
            callable: TerminalIdentityIndex(13),
            result_type: TerminalIdentityIndex(14),
            contract: [0xAA; 32],
            published_may_suspend: true,
            published_may_block: false,
            specialization: Some(CheckedMachineSpecialization {
                template: NominalDeclarationIdentity::new(TerminalIdentityIndex(20)),
                template_entry: NominalDeclarationIdentity::new(TerminalIdentityIndex(21)),
                template_callable: TerminalIdentityIndex(22),
                template_semantic_declaration: TerminalIdentityIndex(23),
                commitment: [0xBB; 32],
                capture: Some(terminal_psi::CheckedMachineCapture {
                    template_identity: TerminalIdentityIndex(30),
                    template_commitment: [0xCC; 32],
                    specialization_commitment: [0xDD; 32],
                }),
            }),
        };
        let mut writer = Writer::default();
        encode(&mut writer, &declaration).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes.len(), 185);
        let mut reader = Reader::new(&bytes);
        assert_eq!(decode(&mut reader).unwrap(), declaration);
        assert_eq!(reader.remaining(), 0);

        let mut bad_extensions = bytes.clone();
        bad_extensions[66] = 4;
        assert!(matches!(
            decode(&mut Reader::new(&bad_extensions)),
            Err(CodecError::InvalidTag("checked machine extensions", 4))
        ));

        let mut bad_round = bytes;
        *bad_round.last_mut().unwrap() = 8;
        assert!(matches!(
            decode(&mut Reader::new(&bad_round)),
            Err(CodecError::InvalidTag("checked crypto round", 8))
        ));
    }
}
