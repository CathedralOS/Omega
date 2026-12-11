//! The package-qualified machine and specialization a callable names.
use crate::CodecError;
use crate::wire::{Reader, Writer, bounded_count};
use terminal_psi::{
    CheckedCryptoRound, CheckedMachineDeclaration, CheckedMachineSpecialization,
    NominalDeclarationIdentity, TerminalIdentityIndex,
};

pub fn encode(writer: &mut Writer, body: &CheckedMachineDeclaration) -> Result<(), CodecError> {
    validate(body)?;
    writer.u32(body.machine.identity().0);
    writer.u32(body.state.identity().0);
    writer.u32(body.semantic_declaration.0);
    writer.len("machine parameter identities", body.parameter_types.len())?;
    writer.reserve(body.parameter_types.len().saturating_mul(4));
    for identity in &body.parameter_types {
        writer.u32(identity.0);
    }
    writer.u32(body.callable.0);
    writer.u32(body.result_type.0);
    writer.bytes(&body.contract);
    writer.boolean(body.published_may_suspend);
    writer.boolean(body.published_may_block);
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
    let param_count = bounded_count(reader, 4)?;
    let mut parameter_types = Vec::new();
    parameter_types
        .try_reserve_exact(param_count)
        .map_err(|_| CodecError::CollectionTooLong("machine parameter identities"))?;
    for _ in 0..param_count {
        parameter_types.push(TerminalIdentityIndex(reader.u32()?));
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

fn validate(body: &CheckedMachineDeclaration) -> Result<(), CodecError> {
    if body.contract == [0; 32]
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
