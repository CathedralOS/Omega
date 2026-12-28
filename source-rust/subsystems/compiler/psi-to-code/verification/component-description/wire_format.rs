// Support module for component-description: encodes and decodes the canonical
// `OMGCMPD\0` binary carrier while enforcing size, roster, and ordering bounds.
use crate::records::*;
use semantic_vocabulary::ServiceId;
const DESCRIPTION_MAGIC: &[u8; 8] = b"OMGCMPD\0";

use ::wire::cursor::{Cursor, Truncated};

type Reader<'a> = Cursor<'a>;

impl From<Truncated> for DescriptionDecodeRejection {
    fn from(_: Truncated) -> Self {
        Self::Corrupt("truncated input")
    }
}

fn roster_len(
    reader: &mut Reader<'_>,
    what: &'static str,
) -> Result<usize, DescriptionDecodeRejection> {
    let count = reader.u32()? as usize;
    if count > MAX_DESCRIPTION_ROSTER {
        return Err(DescriptionDecodeRejection::RosterBoundExceeded(what));
    }
    Ok(count)
}

fn read_identity(
    reader: &mut Reader<'_>,
) -> Result<std::sync::Arc<str>, DescriptionDecodeRejection> {
    let length = reader.u32()? as usize;
    let slice = reader.take(length)?;
    std::str::from_utf8(slice)
        .map(std::sync::Arc::from)
        .map_err(|_| DescriptionDecodeRejection::IdentityInvalid("not utf-8"))
}

fn for_each_sorted<T: Ord>(items: &[T], mut visit: impl FnMut(&T)) {
    if items.is_sorted() {
        for item in items {
            visit(item);
        }
    } else {
        let mut refs: Vec<&T> = items.iter().collect();
        refs.sort_unstable();
        for item in refs {
            visit(item);
        }
    }
}

fn push_u32(output_bytes: &mut Vec<u8>, value: u32) {
    output_bytes.extend_from_slice(&value.to_le_bytes());
}

fn push_u64(output_bytes: &mut Vec<u8>, value: u64) {
    output_bytes.extend_from_slice(&value.to_le_bytes());
}

fn push_identity(output_bytes: &mut Vec<u8>, identity: &str) {
    push_u32(output_bytes, identity.len() as u32);
    output_bytes.extend_from_slice(identity.as_bytes());
}

fn check_publication_bounds(
    description: &ComponentDescription,
    encoded: &[u8],
) -> Result<(), DescribeError> {
    if encoded.len() > MAX_COMPONENT_DESCRIPTION_BYTES {
        return Err(DescribeError::BoundExceeded("byte length"));
    }
    let rosters = [
        ("import roster", description.imports.len()),
        ("export roster", description.exports.len()),
        ("entry roster", description.entries.len()),
        ("outgoing authority roster", description.outgoing.len()),
        ("service bound roster", description.service_bounds.len()),
        ("custody roster", description.custody.len()),
        ("provider roster", description.providers.len()),
        ("obligation roster", description.obligations.len()),
        ("assumption roster", description.assumptions.len()),
    ]
    .into_iter()
    .chain(
        description
            .service_bounds
            .iter()
            .map(|row| ("service bound services roster", row.bound.len())),
    )
    .chain(description.providers.iter().map(|provider| {
        (
            "provider requirement roster",
            provider.requirement_identities.len(),
        )
    }));
    for (what, count) in rosters {
        if count > MAX_DESCRIPTION_ROSTER {
            return Err(DescribeError::BoundExceeded(what));
        }
    }
    Ok(())
}

/// Encode a publication and enforce the receiving protocol's size and roster limits.
pub fn encode_component_description_checked(
    description: &ComponentDescription,
) -> Result<Vec<u8>, DescribeError> {
    let encoded = encode_component_description(description);
    check_publication_bounds(description, &encoded)?;
    Ok(encoded)
}

// @Volatile: the field order, tag bytes, and canonical ascending checks in
// `encode_component_description` and `decode_component_description_with_artifact`
// define the `OMGCMPD\0` schema v4 wire format and must stay symmetric.
pub fn encode_component_description(description: &ComponentDescription) -> Vec<u8> {
    let mut out = Vec::with_capacity(description.artifact_bytes.len().saturating_add(256));
    out.extend_from_slice(DESCRIPTION_MAGIC);
    push_u32(&mut out, description.schema);
    out.push(description.frontier.tag());

    push_u32(&mut out, description.artifact_bytes.len() as u32);
    out.extend_from_slice(&description.artifact_bytes);

    push_u32(&mut out, description.imports.len() as u32);
    for_each_sorted(&description.imports, |slot| {
        push_u32(&mut out, slot.slot);
        push_identity(&mut out, &slot.requirement_identity);
        out.extend_from_slice(&slot.contract_identity);
    });

    push_u32(&mut out, description.exports.len() as u32);
    for_each_sorted(&description.exports, |export| {
        push_identity(&mut out, &export.identity);
    });

    push_u32(&mut out, description.entries.len() as u32);
    for_each_sorted(&description.entries, |entry| {
        out.push(entry.kind.tag());
        push_identity(&mut out, &entry.identity);
        match entry.evidence {
            EntryEvidence::ModuleDerived => out.push(0),
            EntryEvidence::AssumptionBound(digest) => {
                out.push(1);
                out.extend_from_slice(&digest);
            }
        }
    });

    push_u32(&mut out, description.outgoing.len() as u32);
    for_each_sorted(&description.outgoing, |row| {
        out.push(row.class.tag());
        push_identity(&mut out, &row.identity);
        match row.evidence {
            OutgoingEvidence::ModuleDerived => out.push(0),
            OutgoingEvidence::ProviderSealed(digest)
            | OutgoingEvidence::PhysicalMechanism(digest)
            | OutgoingEvidence::AssumptionBound(digest) => {
                out.push(match row.evidence {
                    OutgoingEvidence::ProviderSealed(_) => 1,
                    OutgoingEvidence::PhysicalMechanism(_) => 2,
                    OutgoingEvidence::AssumptionBound(_) => 3,
                    OutgoingEvidence::ModuleDerived => unreachable!(),
                });
                out.extend_from_slice(&digest);
            }
        }
    });

    push_u32(&mut out, description.service_bounds.len() as u32);
    for_each_sorted(&description.service_bounds, |row| {
        push_identity(&mut out, &row.requirement_identity);
        push_u32(&mut out, row.bound.len() as u32);
        for_each_sorted(&row.bound, |service| {
            push_u64(&mut out, service.get());
        });
    });

    push_u32(&mut out, description.custody.len() as u32);
    for_each_sorted(&description.custody, |row| {
        out.push(row.kind.tag());
        push_identity(&mut out, &row.identity);
        match row.evidence {
            CustodyEvidence::ModuleDerived => out.push(0),
            CustodyEvidence::AssumptionBound(digest) => {
                out.push(1);
                out.extend_from_slice(&digest);
            }
        }
    });

    push_u32(&mut out, description.providers.len() as u32);
    for_each_sorted(&description.providers, |provider| {
        push_u64(&mut out, provider.report_identity);
        out.extend_from_slice(&provider.plan_digest);
        push_u32(&mut out, provider.plan_input.len() as u32);
        out.extend_from_slice(&provider.plan_input);
        push_u32(&mut out, provider.requirement_identities.len() as u32);
        for requirement in &provider.requirement_identities {
            push_identity(&mut out, requirement);
        }
    });
    out.extend_from_slice(&description.provider_closure_digest);

    push_u32(&mut out, description.obligations.len() as u32);
    for_each_sorted(&description.obligations, |obligation| {
        out.push(obligation.kind.tag());
        push_identity(&mut out, &obligation.identity);
        push_identity(&mut out, &obligation.detail);
    });

    push_u32(&mut out, description.assumptions.len() as u32);
    for_each_sorted(&description.assumptions, |assumption| {
        out.extend_from_slice(assumption);
    });

    match description.realization_identity {
        Some(identity) => {
            out.push(1);
            out.extend_from_slice(&identity);
        }
        None => out.push(0),
    }
    out
}

#[cfg(test)]
pub fn decode_component_description(
    bytes: &[u8],
) -> Result<ComponentDescription, DescriptionDecodeRejection> {
    decode_component_description_with_artifact(bytes).map(|(description, _artifact)| description)
}

pub fn decode_component_description_with_artifact(
    bytes: &[u8],
) -> Result<
    (
        ComponentDescription,
        terminal_codec::CanonicalTerminalArtifact,
    ),
    DescriptionDecodeRejection,
> {
    if bytes.len() > MAX_COMPONENT_DESCRIPTION_BYTES {
        return Err(DescriptionDecodeRejection::RosterBoundExceeded(
            "description byte length",
        ));
    }
    let mut reader = Cursor::new(bytes);
    if reader.take(DESCRIPTION_MAGIC.len())? != DESCRIPTION_MAGIC {
        return Err(DescriptionDecodeRejection::InvalidMagic);
    }
    let schema = reader.u32()?;
    if schema != COMPONENT_DESCRIPTION_SCHEMA {
        return Err(DescriptionDecodeRejection::UnsupportedTag(
            "description schema",
        ));
    }
    let frontier = DescriptionFrontier::from_tag(reader.byte()?)
        .ok_or(DescriptionDecodeRejection::UnsupportedTag("frontier tag"))?;

    let artifact_length = reader.u32()? as usize;
    let artifact_bytes = reader.take(artifact_length)?.to_vec();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact_bytes)
        .map_err(|_| DescriptionDecodeRejection::Corrupt("embedded artifact did not decode"))?;

    let import_count = roster_len(&mut reader, "import")?;
    let mut imports = Vec::with_capacity(import_count);
    for _ in 0..import_count {
        let slot = reader.u32()?;
        let requirement_identity = read_identity(&mut reader)?;
        let contract_identity = reader.array::<32>()?;
        if imports.last().is_some_and(|prev: &ImportSlot| {
            (prev.slot, prev.requirement_identity.as_ref()) >= (slot, requirement_identity.as_ref())
        }) {
            return Err(DescriptionDecodeRejection::NonCanonicalOrder("import"));
        }
        imports.push(ImportSlot {
            slot,
            requirement_identity,
            contract_identity,
        });
    }

    let export_count = roster_len(&mut reader, "export")?;
    let mut exports = Vec::with_capacity(export_count);
    for _ in 0..export_count {
        let identity = read_identity(&mut reader)?;
        if exports
            .last()
            .is_some_and(|prev: &ExportSurface| prev.identity.as_ref() >= identity.as_ref())
        {
            return Err(DescriptionDecodeRejection::NonCanonicalOrder("export"));
        }
        exports.push(ExportSurface { identity });
    }

    let entry_count = roster_len(&mut reader, "entry")?;
    let mut entries = Vec::with_capacity(entry_count);
    for _ in 0..entry_count {
        let kind = ComponentEntryKind::from_tag(reader.byte()?)
            .ok_or(DescriptionDecodeRejection::UnsupportedTag("entry kind"))?;
        let identity = read_identity(&mut reader)?;
        let evidence = match reader.byte()? {
            0 => EntryEvidence::ModuleDerived,
            1 => EntryEvidence::AssumptionBound(reader.array::<32>()?),
            _ => return Err(DescriptionDecodeRejection::UnsupportedTag("entry evidence")),
        };
        if entries.last().is_some_and(|prev: &ComponentEntry| {
            (prev.kind.tag(), prev.identity.as_ref()) >= (kind.tag(), identity.as_ref())
        }) {
            return Err(DescriptionDecodeRejection::NonCanonicalOrder("entry"));
        }
        entries.push(ComponentEntry {
            kind,
            identity,
            evidence,
        });
    }

    let outgoing_count = roster_len(&mut reader, "outgoing authority")?;
    let mut outgoing = Vec::with_capacity(outgoing_count);
    for _ in 0..outgoing_count {
        let class = OutgoingAuthorityClass::from_tag(reader.byte()?).ok_or(
            DescriptionDecodeRejection::UnsupportedTag("authority class"),
        )?;
        let identity = read_identity(&mut reader)?;
        let evidence = match reader.byte()? {
            0 => OutgoingEvidence::ModuleDerived,
            1 => OutgoingEvidence::ProviderSealed(reader.array::<32>()?),
            2 => OutgoingEvidence::PhysicalMechanism(reader.array::<32>()?),
            3 => OutgoingEvidence::AssumptionBound(reader.array::<32>()?),
            _ => {
                return Err(DescriptionDecodeRejection::UnsupportedTag(
                    "authority evidence",
                ));
            }
        };
        if outgoing.last().is_some_and(|prev: &OutgoingAuthority| {
            (prev.class.tag(), prev.identity.as_ref()) >= (class.tag(), identity.as_ref())
        }) {
            return Err(DescriptionDecodeRejection::NonCanonicalOrder(
                "outgoing authority",
            ));
        }
        outgoing.push(OutgoingAuthority {
            class,
            identity,
            evidence,
        });
    }

    let service_bound_count = roster_len(&mut reader, "service bound")?;
    let mut service_bounds = Vec::with_capacity(service_bound_count);
    for _ in 0..service_bound_count {
        let requirement_identity = read_identity(&mut reader)?;
        let bound_count = roster_len(&mut reader, "service bound services")?;
        let mut bound = Vec::with_capacity(bound_count);
        for _ in 0..bound_count {
            let service = ServiceId::new(reader.u64()?)
                .ok_or(DescriptionDecodeRejection::Corrupt("zero service identity"))?;
            if bound.last().is_some_and(|prev| *prev >= service) {
                return Err(DescriptionDecodeRejection::NonCanonicalOrder(
                    "service bound services",
                ));
            }
            bound.push(service);
        }
        if service_bounds
            .last()
            .is_some_and(|prev: &InstallationServiceBound| {
                (prev.requirement_identity.as_ref(), prev.bound.as_slice())
                    >= (requirement_identity.as_ref(), bound.as_slice())
            })
        {
            return Err(DescriptionDecodeRejection::NonCanonicalOrder(
                "service bound",
            ));
        }
        service_bounds.push(InstallationServiceBound {
            requirement_identity,
            bound,
        });
    }

    let custody_count = roster_len(&mut reader, "custody")?;
    let mut custody = Vec::with_capacity(custody_count);
    for _ in 0..custody_count {
        let kind = CustodyKind::from_tag(reader.byte()?)
            .ok_or(DescriptionDecodeRejection::UnsupportedTag("custody kind"))?;
        let identity = read_identity(&mut reader)?;
        let evidence = match reader.byte()? {
            0 => CustodyEvidence::ModuleDerived,
            1 => CustodyEvidence::AssumptionBound(reader.array::<32>()?),
            _ => {
                return Err(DescriptionDecodeRejection::UnsupportedTag(
                    "custody evidence",
                ));
            }
        };
        if custody.last().is_some_and(|prev: &CustodyConstraint| {
            (prev.kind.tag(), prev.identity.as_ref()) >= (kind.tag(), identity.as_ref())
        }) {
            return Err(DescriptionDecodeRejection::NonCanonicalOrder("custody"));
        }
        custody.push(CustodyConstraint {
            kind,
            identity,
            evidence,
        });
    }

    let provider_count = roster_len(&mut reader, "provider")?;
    let mut providers = Vec::with_capacity(provider_count);
    for _ in 0..provider_count {
        let report_identity = reader.u64()?;
        let plan_digest = reader.array::<32>()?;
        let plan_input_length = reader.u32()? as usize;
        if plan_input_length > MAX_COMPONENT_DESCRIPTION_BYTES {
            return Err(DescriptionDecodeRejection::RosterBoundExceeded(
                "provider plan input",
            ));
        }
        let plan_input = reader.take(plan_input_length)?.to_vec();
        let requirement_count = roster_len(&mut reader, "provider requirement")?;
        let mut requirement_identities = Vec::with_capacity(requirement_count);
        for _ in 0..requirement_count {
            let requirement = read_identity(&mut reader)?;
            if requirement_identities
                .last()
                .is_some_and(|prev: &std::sync::Arc<str>| prev.as_ref() >= requirement.as_ref())
            {
                return Err(DescriptionDecodeRejection::NonCanonicalOrder(
                    "provider requirement",
                ));
            }
            requirement_identities.push(requirement);
        }
        if providers
            .last()
            .is_some_and(|prev: &RetainedProvider| prev.report_identity >= report_identity)
        {
            return Err(DescriptionDecodeRejection::NonCanonicalOrder("provider"));
        }
        providers.push(RetainedProvider {
            report_identity,
            plan_digest,
            plan_input,
            requirement_identities,
        });
    }
    let provider_closure_digest = reader.array::<32>()?;

    let obligation_count = roster_len(&mut reader, "obligation")?;
    let mut obligations = Vec::with_capacity(obligation_count);
    for _ in 0..obligation_count {
        let kind = ObligationKind::from_tag(reader.byte()?).ok_or(
            DescriptionDecodeRejection::UnsupportedTag("obligation kind"),
        )?;
        let identity = read_identity(&mut reader)?;
        let detail = read_identity(&mut reader)?;
        if obligations
            .last()
            .is_some_and(|prev: &InstallationObligation| {
                (prev.kind.tag(), prev.identity.as_ref()) >= (kind.tag(), identity.as_ref())
            })
        {
            return Err(DescriptionDecodeRejection::NonCanonicalOrder("obligation"));
        }
        obligations.push(InstallationObligation {
            kind,
            identity,
            detail,
        });
    }

    let assumption_count = roster_len(&mut reader, "assumption")?;
    let mut assumptions = Vec::with_capacity(assumption_count);
    for _ in 0..assumption_count {
        let assumption = reader.array::<32>()?;
        if assumptions.last().is_some_and(|prev| *prev >= assumption) {
            return Err(DescriptionDecodeRejection::NonCanonicalOrder("assumption"));
        }
        assumptions.push(assumption);
    }

    let realization_identity = match reader.byte()? {
        0 => None,
        1 => Some(reader.array::<32>()?),
        _ => {
            return Err(DescriptionDecodeRejection::UnsupportedTag(
                "realization presence",
            ));
        }
    };

    if reader.remaining() != 0 {
        return Err(DescriptionDecodeRejection::Corrupt("trailing bytes"));
    }

    Ok((
        ComponentDescription {
            schema,
            frontier,
            artifact_bytes,
            imports,
            exports,
            entries,
            outgoing,
            service_bounds,
            custody,
            providers,
            provider_closure_digest,
            obligations,
            assumptions,
            realization_identity,
        },
        artifact,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identity_longer_than_one_kibibyte_round_trips() {
        let identity = "export:requirement:".to_owned() + &"x".repeat(4096);
        let mut encoded = Vec::new();
        push_identity(&mut encoded, &identity);
        let mut reader = Cursor::new(&encoded);
        assert_eq!(read_identity(&mut reader), Ok(identity.into()));
    }
}
