// Length-framed commit-intent journal (`PackageFileJournal`) for `build.omg` and `omega.lock` before/after byte pairs.
// Each present row is `name length\n`, `length` raw bytes, and `\n` (only `before-lock` may be `before-lock absent\n`), and recovery validates the complete envelope zero-copy directly against the input buffer.

use super::{PackagePublicationError, PackagePublicationLimits};

use crate::transaction::PackageCommandKind;

const HEADER: &[u8] = b"omega-package-transaction 2\n";
const INSTALL: &[u8] = b"install ";
const UPDATE: &[u8] = b"update ";

/// The proposal may disappear after the pair was written and before its journal was removed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ReviewedProposal {
    pub kind: PackageCommandKind,
    pub digest: [u8; 32],
}
const BEFORE_BUILD: &[u8] = b"before-build ";
const AFTER_BUILD: &[u8] = b"after-build ";
const BEFORE_LOCK: &[u8] = b"before-lock ";
const AFTER_LOCK: &[u8] = b"after-lock ";
const ABSENT: &[u8] = b"absent\n";
const DECIMAL_CAPACITY: usize = usize::MAX.ilog10() as usize + 1;

#[derive(Debug, PartialEq, Eq)]
pub(super) struct PackageFileJournal<'a> {
    pub proposal: ReviewedProposal,
    pub before_build: &'a [u8],
    pub after_build: &'a [u8],
    pub before_lock: Option<&'a [u8]>,
    pub after_lock: &'a [u8],
}

impl<'a> PackageFileJournal<'a> {
    pub(super) fn encode(
        &self,
        limits: PackagePublicationLimits,
    ) -> Result<Vec<u8>, PackagePublicationError> {
        let rows = [
            (BEFORE_BUILD, Some(self.before_build)),
            (AFTER_BUILD, Some(self.after_build)),
            (BEFORE_LOCK, self.before_lock),
            (AFTER_LOCK, Some(self.after_lock)),
        ];
        let command = match self.proposal.kind {
            PackageCommandKind::Install => INSTALL,
            PackageCommandKind::Update => UPDATE,
        };
        let mut total = HEADER.len() + command.len() + 64 + 1;
        for (name, payload) in rows {
            let row_length = if let Some(payload) = payload {
                if payload.len() > limits.maximum_file_bytes {
                    return Err(PackagePublicationError::ByteLimitExceeded);
                }
                payload
                    .len()
                    .checked_add(decimal_len(payload.len()))
                    .and_then(|length| length.checked_add(2))
                    .ok_or(PackagePublicationError::ByteLimitExceeded)?
            } else {
                ABSENT.len()
            };
            total = total
                .checked_add(name.len())
                .and_then(|length| length.checked_add(row_length))
                .ok_or(PackagePublicationError::ByteLimitExceeded)?;
        }
        if total > limits.maximum_journal_bytes {
            return Err(PackagePublicationError::ByteLimitExceeded);
        }
        let mut bytes = Vec::new();
        crate::reserve!(bytes, total, PackagePublicationError);
        bytes.extend_from_slice(HEADER);
        bytes.extend_from_slice(command);
        bytes.extend_from_slice(&crate::lock::hex::encode_hex_digest(&self.proposal.digest));
        bytes.push(b'\n');
        for (name, payload) in rows {
            bytes.extend_from_slice(name);
            if let Some(payload) = payload {
                let mut decimal = [0; DECIMAL_CAPACITY];
                bytes.extend_from_slice(decimal_bytes(payload.len(), &mut decimal));
                bytes.push(b'\n');
                bytes.extend_from_slice(payload);
                bytes.push(b'\n');
            } else {
                bytes.extend_from_slice(ABSENT);
            }
        }
        Ok(bytes)
    }

    pub(super) fn recover(
        bytes: &'a [u8],
        limits: PackagePublicationLimits,
    ) -> Result<Self, PackagePublicationError> {
        if bytes.len() > limits.maximum_journal_bytes {
            return Err(PackagePublicationError::ByteLimitExceeded);
        }
        let mut remaining = bytes
            .strip_prefix(HEADER)
            .ok_or(PackagePublicationError::InvalidJournal("invalid header"))?;
        let kind = if let Some(rest) = remaining.strip_prefix(INSTALL) {
            remaining = rest;
            PackageCommandKind::Install
        } else {
            consume(&mut remaining, UPDATE)?;
            PackageCommandKind::Update
        };
        let digest = remaining
            .get(..64)
            .and_then(crate::lockfile::hex::hex_digest_bytes)
            .ok_or(PackagePublicationError::InvalidJournal(
                "invalid proposal digest",
            ))?;
        remaining = &remaining[64..];
        consume(&mut remaining, b"\n")?;
        let proposal = ReviewedProposal { kind, digest };
        let before_build = read_required(&mut remaining, BEFORE_BUILD, &limits)?;
        let after_build = read_required(&mut remaining, AFTER_BUILD, &limits)?;
        consume(&mut remaining, BEFORE_LOCK)?;
        let before_lock = if let Some(rest) = remaining.strip_prefix(ABSENT) {
            remaining = rest;
            None
        } else {
            Some(read_payload(&mut remaining, &limits)?)
        };
        let after_lock = read_required(&mut remaining, AFTER_LOCK, &limits)?;
        if !remaining.is_empty() {
            return Err(PackagePublicationError::InvalidJournal("trailing bytes"));
        }

        Ok(Self {
            proposal,
            before_build,
            after_build,
            before_lock,
            after_lock,
        })
    }
}

const fn decimal_len(value: usize) -> usize {
    match value.checked_ilog10() {
        Some(power) => power as usize + 1,
        None => 1,
    }
}

fn decimal_bytes(mut length: usize, storage: &mut [u8; DECIMAL_CAPACITY]) -> &[u8] {
    let mut start = storage.len();
    loop {
        start -= 1;
        storage[start] = b'0' + (length % 10) as u8;
        length /= 10;
        if length == 0 {
            return &storage[start..];
        }
    }
}

fn consume(remaining: &mut &[u8], prefix: &[u8]) -> Result<(), PackagePublicationError> {
    *remaining = remaining
        .strip_prefix(prefix)
        .ok_or(PackagePublicationError::InvalidJournal("unexpected row"))?;
    Ok(())
}

fn read_required<'a>(
    remaining: &mut &'a [u8],
    name: &[u8],
    limits: &PackagePublicationLimits,
) -> Result<&'a [u8], PackagePublicationError> {
    consume(remaining, name)?;
    read_payload(remaining, limits)
}

fn read_payload<'a>(
    remaining: &mut &'a [u8],
    limits: &PackagePublicationLimits,
) -> Result<&'a [u8], PackagePublicationError> {
    let end = remaining.iter().position(|byte| *byte == b'\n').ok_or(
        PackagePublicationError::InvalidJournal("missing length terminator"),
    )?;
    let digits = &remaining[..end];
    if digits.is_empty() || (digits.len() > 1 && digits[0] == b'0') {
        return Err(PackagePublicationError::InvalidJournal(
            "noncanonical length",
        ));
    }
    let mut length = 0usize;
    for &digit in digits {
        if !digit.is_ascii_digit() {
            return Err(PackagePublicationError::InvalidJournal(
                "noncanonical length",
            ));
        }
        length = length
            .checked_mul(10)
            .and_then(|length| length.checked_add(usize::from(digit - b'0')))
            .ok_or(PackagePublicationError::InvalidJournal("length overflow"))?;
    }
    if length > limits.maximum_file_bytes {
        return Err(PackagePublicationError::ByteLimitExceeded);
    }
    let payload_and_rest = &remaining[end + 1..];
    let payload = payload_and_rest
        .get(..length)
        .ok_or(PackagePublicationError::InvalidJournal("truncated payload"))?;
    *remaining = payload_and_rest[length..].strip_prefix(b"\n").ok_or(
        PackagePublicationError::InvalidJournal("missing payload terminator"),
    )?;
    Ok(payload)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn journal_encodes_and_recovers_zero_copy_with_and_without_before_lock() {
        let limits = PackagePublicationLimits::default();
        let install_journal = PackageFileJournal {
            proposal: ReviewedProposal {
                kind: PackageCommandKind::Install,
                digest: [0x5a; 32],
            },
            before_build: b"old build",
            after_build: b"new build",
            before_lock: None,
            after_lock: b"new lock",
        };
        let encoded_install = install_journal.encode(limits).unwrap();
        let recovered_install = PackageFileJournal::recover(&encoded_install, limits).unwrap();
        assert_eq!(recovered_install, install_journal);

        let update_journal = PackageFileJournal {
            proposal: ReviewedProposal {
                kind: PackageCommandKind::Update,
                digest: [0xa5; 32],
            },
            before_build: b"build v1",
            after_build: b"build v2",
            before_lock: Some(b"lock v1"),
            after_lock: b"lock v2",
        };
        let encoded_update = update_journal.encode(limits).unwrap();
        let recovered_update = PackageFileJournal::recover(&encoded_update, limits).unwrap();
        assert_eq!(recovered_update, update_journal);

        let mut trailing = encoded_update.clone();
        trailing.push(b'x');
        assert!(matches!(
            PackageFileJournal::recover(&trailing, limits),
            Err(PackagePublicationError::InvalidJournal("trailing bytes"))
        ));
    }
}
