// Canonical binary encoder for versioned analysis reports (`OMANALY\0` v1).
use super::*;
use ::wire::codec_bytes::{encode_header, encode_option_u64, patch_encoded, write_u32, write_u64};

struct Tables<'a> {
    strings: Vec<&'a str>,         // Sorted, deduplicated UTF-8 table.
    identities: Vec<Identity<'a>>, // Sorted, deduplicated `(kind, id, name)` table.
}

fn index(value: usize) -> Result<u32, WireError> {
    u32::try_from(value).map_err(|_| WireError::LengthOverflow)
}

fn reference<Row: Ord>(out: &mut Vec<u8>, table: &[Row], row: Row) -> Result<(), WireError> {
    let ordinal = table
        .binary_search(&row)
        .map_err(|_| WireError::InvalidReference)?;
    write_u32(out, index(ordinal)?);
    Ok(())
}

fn subject(finding: &Finding) -> Identity<'_> {
    (
        finding.rule().subject_kind(),
        finding.subject_id,
        &finding.subject,
    )
}

impl<'a> Tables<'a> {
    fn collect(report: &'a Report) -> Result<Self, WireError> {
        let mut strings = vec![report.target.as_str()];
        let mut identities = Vec::new();
        for finding in &report.findings {
            validate(finding, &report.config)?;
            strings.push(&finding.subject);
            identities.push(subject(finding));
            if let Some(location) = &finding.location {
                strings.push(&location.path);
            }
            match &finding.evidence {
                Evidence::Padding(padding) => {
                    strings.extend(padding.fields.iter().map(|field| field.name.as_str()))
                }
                Evidence::Sparse(sparse) => {
                    strings.push(&sparse.name);
                    identities.push((RECORD, sparse.element, sparse.name.as_str()));
                    strings.extend(sparse.fields.iter().map(String::as_str));
                }
                Evidence::Allocation(allocation) => strings.extend(allocation.via.as_deref()),
            }
        }
        // Check :WireTextLimit BEFORE deduplicating so we sum the exact owned
        // string bytes the decoder will allocate when rebuilding `Report`.
        strings
            .iter()
            .try_fold(TEXT_LIMIT, |remaining, text| {
                remaining.checked_sub(text.len())
            })
            .ok_or(WireError::LengthOverflow)?;
        // Canonical sorted, deduplicated tables match `decode::table`'s strict ordering check.
        strings.sort_unstable();
        strings.dedup();
        identities.sort_unstable();
        identities.dedup();
        Ok(Self {
            strings,
            identities,
        })
    }

    fn write(&self, out: &mut Vec<u8>) -> Result<(), WireError> {
        write_u32(out, index(self.strings.len())?);
        for text in &self.strings {
            write_u32(out, index(text.len())?);
            out.extend_from_slice(text.as_bytes());
        }
        write_u32(out, index(self.identities.len())?);
        for &(kind, id, name) in &self.identities {
            out.push(kind);
            write_u64(out, id);
            reference(out, &self.strings, name)?;
        }
        Ok(())
    }

    fn finding(&self, out: &mut Vec<u8>, finding: &Finding) -> Result<(), WireError> {
        out.extend([
            finding.rule().tag(),
            finding.observation.tag(),
            finding.advice.tag(),
        ]);
        reference(out, &self.identities, subject(finding))?;
        out.push(u8::from(finding.location.is_some()));
        if let Some(location) = &finding.location {
            reference(out, &self.strings, location.path.as_str())?;
            write_u32(out, location.line);
            write_u32(out, location.column);
        }
        match &finding.evidence {
            Evidence::Padding(padding) => {
                for value in [
                    padding.size,
                    padding.alignment,
                    padding.storage,
                    padding.interior,
                    padding.trailing,
                    padding.alternative,
                ] {
                    write_u32(out, value);
                }
                write_u32(out, index(padding.fields.len())?);
                for field in &padding.fields {
                    reference(out, &self.strings, field.name.as_str())?;
                    write_u32(out, field.offset);
                    write_u32(out, field.size);
                    write_u32(out, field.alignment);
                }
                for &ordinal in &padding.order {
                    write_u32(out, ordinal);
                }
            }
            Evidence::Sparse(sparse) => {
                reference(
                    out,
                    &self.identities,
                    (RECORD, sparse.element, sparse.name.as_str()),
                )?;
                write_u64(out, sparse.cycle);
                write_u32(out, sparse.element_size);
                write_u32(out, sparse.accessed_bytes);
                write_u32(out, index(sparse.fields.len())?);
                for field in &sparse.fields {
                    reference(out, &self.strings, field.as_str())?;
                }
            }
            Evidence::Allocation(allocation) => {
                write_u64(out, allocation.block);
                write_u64(out, allocation.operation);
                write_u64(out, allocation.cycle);
                out.extend([allocation.kind.tag(), allocation.lifetime.tag()]);
                encode_option_u64(out, allocation.requested);
                encode_option_u64(out, allocation.bound);
                out.push(u8::from(allocation.via.is_some()));
                if let Some(via) = &allocation.via {
                    reference(out, &self.strings, via.as_str())?;
                }
                encode_option_u64(out, allocation.max_visits);
            }
        }
        Ok(())
    }
}

/// Encode a report in display order, preserving the CLI's finding numbers.
pub fn encode(report: &Report) -> Result<Vec<u8>, WireError> {
    let config = report.config;
    config.validate().map_err(|_| WireError::InvalidConfig)?;
    let tables = Tables::collect(report)?;
    let mut out = Vec::new();
    encode_header(&mut out, MAGIC, VERSION);
    tables.write(&mut out)?;
    reference(&mut out, &tables.strings, report.target.as_str())?;
    out.extend([
        config.padding as u8,
        config.sparse as u8,
        config.allocations as u8,
    ]);
    write_u32(&mut out, config.min_padding);
    write_u32(&mut out, config.min_padding_percent);
    write_u32(&mut out, config.min_element_size);
    write_u32(&mut out, config.max_access_percent);
    write_u64(&mut out, config.min_allocation);
    write_u64(&mut out, report.types);
    write_u64(&mut out, report.machines);
    write_u64(&mut out, report.cycles);
    write_u64(&mut out, report.duplicates);
    encode_option_u64(&mut out, report.source_lines);
    write_u32(&mut out, index(report.findings.len())?);
    for finding in &report.findings {
        // Reserve a 4-byte length prefix and back-patch it in place after
        // encoding the finding body, avoiding a per-finding temporary buffer.
        let offset = out.len();
        write_u32(&mut out, 0);
        tables.finding(&mut out, finding)?;
        let length = index(out.len() - offset - 4)?;
        patch_encoded(&mut out, offset, length.to_le_bytes());
    }
    Ok(out)
}
