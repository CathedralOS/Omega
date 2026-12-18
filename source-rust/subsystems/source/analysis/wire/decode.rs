// Validating binary decoder for versioned analysis reports (`OMANALY\0` v1).
use super::*;
use ::wire::{codec_bytes::decode_header, cursor::Cursor};

struct Tables<'a> {
    strings: Vec<&'a str>,
    identities: Vec<Identity<'a>>,
    remaining_text: usize, // Remaining byte budget for owned string copies (:WireTextLimit).
}

fn flag(input: &mut Cursor<'_>) -> Result<bool, WireError> {
    match input.byte()? {
        0 => Ok(false),
        1 => Ok(true),
        tag => Err(WireError::InvalidTag(tag)),
    }
}

fn optional_number(input: &mut Cursor<'_>) -> Result<Option<u64>, WireError> {
    Ok(flag(input)?.then(|| input.u64()).transpose()?)
}

fn reference<Row: Copy>(input: &mut Cursor<'_>, table: &[Row]) -> Result<Row, WireError> {
    table
        .get(input.u32()? as usize)
        .copied()
        .ok_or(WireError::InvalidReference)
}

// Read a length-prefixed canonical table. `input.counted(width)` ensures enough
// remaining bytes exist for `count` minimal rows before looping, and rejecting
// `*previous >= row` enforces strictly increasing, duplicate-free entries.
fn table<'a, Row: Ord>(
    input: &mut Cursor<'a>,
    width: usize,
    read: impl Fn(&mut Cursor<'a>) -> Result<Row, WireError>,
) -> Result<Vec<Row>, WireError> {
    let mut rows = Vec::new();
    for _ in 0..input.counted(width)? {
        let row = read(input)?;
        if rows.last().is_some_and(|previous| *previous >= row) {
            return Err(WireError::InvalidTable);
        }
        rows.push(row);
    }
    Ok(rows)
}

impl<'a> Tables<'a> {
    fn read(input: &mut Cursor<'a>) -> Result<Self, WireError> {
        let strings = table(input, 4, |input| {
            let length = input.u32()? as usize;
            std::str::from_utf8(input.take(length)?).map_err(|_| WireError::InvalidTable)
        })?;
        let identities = table(input, 13, |input| {
            let kind = input.byte()?;
            let id = input.u64()?;
            if !matches!(kind, RECORD | MACHINE) || id == 0 {
                return Err(WireError::InvalidTable);
            }
            Ok((kind, id, reference(input, &strings)?))
        })?;
        Ok(Self {
            strings,
            identities,
            remaining_text: TEXT_LIMIT,
        })
    }

    fn copy(&mut self, text: &str) -> Result<String, WireError> {
        self.remaining_text = self
            .remaining_text
            .checked_sub(text.len())
            .ok_or(WireError::LengthOverflow)?;
        Ok(text.to_owned())
    }

    fn text(&mut self, input: &mut Cursor<'_>) -> Result<String, WireError> {
        self.copy(reference(input, &self.strings)?)
    }

    fn identity(
        &mut self,
        input: &mut Cursor<'_>,
        expected: u8,
    ) -> Result<(u64, String), WireError> {
        let (kind, id, name) = reference(input, &self.identities)?;
        if kind != expected {
            return Err(WireError::InvalidReference);
        }
        Ok((id, self.copy(name)?))
    }

    fn finding(&mut self, input: &mut Cursor<'_>) -> Result<Finding, WireError> {
        let tag = input.byte()?;
        let rule = Rule::from_tag(tag).map_err(|_| WireError::UnknownRule(tag))?;
        let observation = Confidence::from_tag(input.byte()?)?;
        let advice = Confidence::from_tag(input.byte()?)?;
        let (subject_id, subject) = self.identity(input, rule.subject_kind())?;
        let location = if flag(input)? {
            Some(Location {
                path: self.text(input)?,
                line: input.u32()?,
                column: input.u32()?,
            })
        } else {
            None
        };
        let evidence = match rule {
            Rule::Padding => {
                let size = input.u32()?;
                let alignment = input.u32()?;
                let storage = input.u32()?;
                let interior = input.u32()?;
                let trailing = input.u32()?;
                let alternative = input.u32()?;
                let count = input.counted(20)?;
                let mut fields = Vec::with_capacity(count);
                for _ in 0..count {
                    fields.push(Field {
                        name: self.text(input)?,
                        offset: input.u32()?,
                        size: input.u32()?,
                        alignment: input.u32()?,
                    });
                }
                let order = (0..count).map(|_| input.u32()).collect::<Result<_, _>>()?;
                Evidence::Padding(Padding {
                    size,
                    alignment,
                    storage,
                    interior,
                    trailing,
                    alternative,
                    fields,
                    order,
                })
            }
            Rule::Sparse => {
                let (element, name) = self.identity(input, RECORD)?;
                let cycle = input.u64()?;
                let element_size = input.u32()?;
                let accessed_bytes = input.u32()?;
                let fields = (0..input.counted(4)?)
                    .map(|_| self.text(input))
                    .collect::<Result<_, _>>()?;
                Evidence::Sparse(Sparse {
                    element,
                    name,
                    cycle,
                    element_size,
                    accessed_bytes,
                    fields,
                })
            }
            Rule::Allocation => Evidence::Allocation(Allocation {
                block: input.u64()?,
                operation: input.u64()?,
                cycle: input.u64()?,
                kind: AllocationKind::from_tag(input.byte()?)?,
                lifetime: Lifetime::from_tag(input.byte()?)?,
                requested: optional_number(input)?,
                bound: optional_number(input)?,
                via: flag(input)?.then(|| self.text(input)).transpose()?,
                max_visits: optional_number(input)?,
            }),
        };
        Ok(Finding {
            subject_id,
            subject,
            observation,
            advice,
            location,
            evidence,
        })
    }
}

/// Decode and validate one complete report. Unknown versions and rules are errors.
pub fn decode(bytes: &[u8]) -> Result<Report, WireError> {
    let mut input = Cursor::new(bytes);
    decode_header(
        &mut input,
        MAGIC,
        VERSION,
        || WireError::WrongMagic,
        WireError::UnsupportedVersion,
    )?;
    let mut tables = Tables::read(&mut input)?;
    let target = tables.text(&mut input)?;
    let config = Config {
        padding: flag(&mut input)?,
        sparse: flag(&mut input)?,
        allocations: flag(&mut input)?,
        min_padding: input.u32()?,
        min_padding_percent: input.u32()?,
        min_element_size: input.u32()?,
        max_access_percent: input.u32()?,
        min_allocation: input.u64()?,
    };
    config.validate().map_err(|_| WireError::InvalidConfig)?;
    let types = input.u64()?;
    let machines = input.u64()?;
    let cycles = input.u64()?;
    let duplicates = input.u64()?;
    let source_lines = optional_number(&mut input)?;
    let mut findings = Vec::new();
    for _ in 0..input.counted(12)? {
        let length = input.u32()? as usize;
        // Slice each finding to its declared frame length and require exact
        // consumption so malformed or padded frames never silently slip past.
        let mut record = Cursor::new(input.take(length)?);
        let finding = tables.finding(&mut record)?;
        validate(&finding, &config)?;
        findings.push(finding);
        if record.remaining() != 0 {
            return Err(WireError::InvalidLength);
        }
    }
    if input.remaining() != 0 {
        return Err(WireError::InvalidLength);
    }
    Ok(Report {
        target,
        config,
        types,
        machines,
        cycles,
        duplicates,
        source_lines,
        findings,
    })
}
