//! Nominal lookup is a sparse map from machine slots to declaration families.
//! Specializations often share the nominal digest but never share ABI or body
//! keys by implication. A page spans all slots addressable by one byte.
use super::{Cursor, Digest, MachineKey};

const PAGE: usize = 256;
const DIRECT: u8 = 1;
const ALIAS: u8 = 2;

// Only first occurrences enter the bucket chains. A bucket is a search
// accelerator, never a test of identity.
struct Families {
    heads: [u16; PAGE],
    previous: [u16; PAGE],
}

impl Families {
    fn empty() -> Self {
        Self {
            heads: [0; PAGE],
            previous: [0; PAGE],
        }
    }

    fn intern(&mut self, page: &[MachineKey], slot: usize, digest: &Digest) -> Option<usize> {
        let bucket = usize::from(digest[0]);
        let mut link = self.heads[bucket];
        while link != 0 {
            let prior = usize::from(link) - 1;
            if &page[prior].identity_hash == digest {
                return Some(prior);
            }
            link = self.previous[prior];
        }
        self.previous[slot] = self.heads[bucket];
        self.heads[bucket] = slot as u16 + 1;
        None
    }
}

pub(super) fn write(output: &mut Vec<u8>, machines: &[MachineKey]) {
    let mut start = output.len();
    output.resize(start + machines.len().div_ceil(4), 0);
    for page in machines.chunks(PAGE) {
        let mut families = Families::empty();
        for (slot, machine) in page.iter().enumerate() {
            let digest = &machine.identity_hash;
            if *digest == [0; 32] {
                continue;
            }
            let kind = if let Some(prior) = families.intern(page, slot, digest) {
                output.push(prior as u8);
                ALIAS
            } else {
                output.extend_from_slice(digest);
                DIRECT
            };
            output[start + slot / 4] |= kind << (slot % 4 * 2);
        }
        start += PAGE / 4;
    }
}

fn kind(tags: &[u8], slot: usize) -> u8 {
    (tags[slot / 4] >> (slot % 4 * 2)) & 3
}

pub(super) fn read(cursor: &mut Cursor<'_>, machines: &mut [MachineKey]) -> Option<()> {
    let count = machines.len();
    let mut tags = cursor.take(count.div_ceil(4)).ok()?;
    if !count.is_multiple_of(4) && tags.last()? >> (count % 4 * 2) != 0 {
        return None;
    }
    let mut present = false;
    for page in machines.chunks_mut(PAGE) {
        let mut families = Families::empty();
        for slot in 0..page.len() {
            let digest = match kind(tags, slot) {
                0 => [0; 32],
                DIRECT => {
                    let digest = cursor.array().ok()?;
                    if digest == [0; 32] || families.intern(page, slot, &digest).is_some() {
                        return None;
                    }
                    present = true;
                    digest
                }
                ALIAS => {
                    let prior = usize::from(cursor.take(1).ok()?[0]);
                    if prior >= slot || kind(tags, prior) != DIRECT {
                        return None;
                    }
                    page[prior].identity_hash
                }
                _ => return None,
            };
            page[slot].identity_hash = digest;
        }
        tags = &tags[page.len().div_ceil(4)..];
    }
    present.then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(digest: Digest) -> MachineKey {
        MachineKey {
            identity_hash: digest,
            abi_hash: [1; 32],
            content_sha256: [2; 32],
        }
    }

    #[test]
    fn first_slot_is_local_to_each_page_and_matches_the_entire_key() {
        let mut machines = vec![key([7; 32]); PAGE + 2];
        machines[1].identity_hash[31] = 8;
        machines[2] = key([0; 32]);
        machines[3] = machines[1].clone();
        let mut bytes = Vec::new();
        write(&mut bytes, &machines);
        assert_eq!(bytes[0], 0b10000101);
        assert_eq!(bytes[PAGE / 4], 0b1001);
        assert_eq!(bytes[PAGE / 4 + 1 + 64], 1);
        assert_eq!(
            bytes.len(),
            machines.len().div_ceil(4) + 3 * 32 + machines.len() - 4
        );
        let mut cursor = Cursor::new(&bytes);
        let mut decoded = vec![key([0; 32]); machines.len()];
        read(&mut cursor, &mut decoded).unwrap();
        assert_eq!(cursor.remaining(), 0);
        assert_eq!(decoded, machines);
    }

    #[test]
    fn reject_duplicate_literals_missing_slots_chains_and_cross_page_aliases() {
        let mut data = Vec::new();
        write(
            &mut data,
            &[key([7; 32]), key([0; 32]), key([7; 32]), key([7; 32])],
        );
        for prior in [1, 2, 3, 255] {
            data[34] = prior;
            assert!(read(&mut Cursor::new(&data), &mut vec![key([0; 32]); 4]).is_none());
        }
        let mut duplicate = vec![5];
        duplicate.extend_from_slice(&[7; 64]);
        assert!(read(&mut Cursor::new(&duplicate), &mut vec![key([0; 32]); 2]).is_none());
        let mut across = vec![0; PAGE / 4 + 1];
        across[0] = DIRECT;
        across[PAGE / 4] = ALIAS;
        across.extend_from_slice(&[7; 32]);
        across.push(0);
        assert!(read(&mut Cursor::new(&across), &mut vec![key([0; 32]); PAGE + 1]).is_none());
    }
}
