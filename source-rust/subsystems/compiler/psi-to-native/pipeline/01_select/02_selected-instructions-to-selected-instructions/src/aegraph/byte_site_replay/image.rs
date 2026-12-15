//! Independent literal-content census for a direct x86-64 Mach-O dylib.
//! An address may be rematerialized. Check coverage and payloads without
//! attributing physical registers to individual selected instructions.
use iced_x86::{Code, Decoder, DecoderOptions, Register};

mod consumers;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Consumer {
    Indexed(usize),
    Descriptor(usize),
    AddressOnly,
}

pub(super) struct Literal {
    pub(super) consumer: Consumer,
    pub(super) follows: bool,
    pub(super) bytes: Vec<u8>,
    pub(super) alignment: usize,
}
fn word(bytes: &[u8], offset: usize) -> usize {
    u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap()) as usize
}
fn wide(bytes: &[u8], offset: usize) -> usize {
    u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap())
        .try_into()
        .unwrap()
}

fn text_section(image: &[u8]) -> &[u8] {
    assert_eq!(
        (word(image, 0), word(image, 4), word(image, 12)),
        (0xfeedfacf, 0x01000007, 6),
        "expected x86-64 Mach-O dylib"
    );
    let end = 32 + word(image, 20);
    let mut commands = &image[32..end];
    let mut text = None;
    for _ in 0..word(image, 16) {
        let size = word(commands, 4);
        assert!(size >= 8 && size.is_multiple_of(8));
        let command = &commands[..size];
        commands = &commands[size..];
        if word(command, 0) != 0x19 || &command[8..24] != b"__TEXT\0\0\0\0\0\0\0\0\0\0" {
            continue;
        }
        assert!(text.is_none() && size == 152 && word(command, 64) == 1);
        assert_eq!(word(command, 60), 5, "expected read-only executable text");
        let section = &command[72..];
        assert_eq!(&section[..16], b"__text\0\0\0\0\0\0\0\0\0\0");
        assert_eq!(&section[16..32], &command[8..24]);
        let start = word(section, 48);
        let length = wide(section, 40);
        let relative = start.checked_sub(wide(command, 40)).unwrap();
        assert!(start >= end && start.is_multiple_of(16) && length.is_multiple_of(16));
        assert_eq!(
            wide(command, 24).checked_add(relative),
            Some(wide(section, 32))
        );
        assert!(wide(section, 32).is_multiple_of(16));
        let limit = relative.checked_add(length).unwrap();
        assert!(limit <= wide(command, 32) && limit <= wide(command, 48));
        text = Some(&image[start..start.checked_add(length).unwrap()]);
    }
    assert!(commands.is_empty());
    text.expect("missing text section")
}

struct Reference {
    offset: usize,
    start: usize,
    end: usize,
    register: Register,
}

// A content census alone cannot distinguish two swapped addresses.
// Bind consecutive selections to a unique consecutive instruction run.
fn ordered_runs(text: &[u8], literals: &[Literal], references: &[Reference]) -> usize {
    let mut used = vec![false; references.len()];
    let mut count = 0;
    let mut start = 0;
    while start < literals.len() {
        assert!(!literals[start].follows);
        let mut end = start + 1;
        while end < literals.len() && literals[end].follows {
            end += 1;
        }
        let group = &literals[start..end];
        if group.len() > 1 {
            let mut candidates =
                references
                    .windows(group.len())
                    .enumerate()
                    .filter(|(_, window)| {
                        window.windows(2).all(|pair| pair[0].end == pair[1].start)
                            && window.iter().zip(group).all(|(address, literal)| {
                                text[address.offset..].starts_with(&literal.bytes)
                            })
                    });
            let (position, window) = candidates
                .next()
                .expect("missing ordered literal addresses");
            assert!(candidates.next().is_none(), "ambiguous literal group");
            for (index, address) in window.iter().enumerate() {
                assert!(
                    !std::mem::replace(&mut used[position + index], true),
                    "overlapping literal groups"
                );
                assert!(
                    window[..index]
                        .iter()
                        .all(|other| other.register != address.register),
                    "overwritten literal pointer"
                );
            }
            count += group.len();
        }
        start = end;
    }
    count
}

// Direct images append the literal pool to code. Decode instructions,
// including alignment padding, up to the earliest referenced pool byte.
fn addresses(text: &[u8]) -> Vec<Reference> {
    let mut decoder = Decoder::new(64, text, DecoderOptions::NONE);
    let mut limit = text.len();
    let mut addresses = Vec::new();
    while decoder.position() < limit {
        let instruction = decoder.decode();
        assert!(
            !instruction.is_invalid(),
            "invalid instruction before literal pool"
        );
        if instruction.is_ip_rel_memory_operand() {
            assert_eq!(
                instruction.code(),
                Code::Lea_r64_m,
                "unsupported PC-relative operand"
            );
            assert_eq!(instruction.memory_base(), Register::RIP);
            let target = usize::try_from(instruction.ip_rel_memory_address()).unwrap();
            assert!(target < text.len(), "address outside text");
            limit = limit.min(target);
            addresses.push(Reference {
                offset: target,
                start: instruction.ip() as usize,
                end: decoder.position(),
                register: instruction.op0_register(),
            });
        }
        assert!(decoder.position() <= limit, "literal overlaps code");
    }
    assert!(!addresses.is_empty(), "missing literal references");
    addresses
}
pub(super) fn check(image: &[u8], literals: &[Literal]) {
    let text = text_section(image);
    let mut references = addresses(text);
    let ordered = ordered_runs(text, literals, &references);
    let total = references.len();
    references.sort_unstable_by_key(|reference| reference.offset);
    let mut covered = vec![false; literals.len()];
    let mut cursor = references[0].offset;
    let code = &text[..cursor];
    let mut indexed = 0;
    let mut descriptors = 0;
    let mut overwritten = 0;
    let mut address_only = 0;
    let mut unique = 0;
    let mut bytes = 0;
    for group in references.chunk_by(|left, right| left.offset == right.offset) {
        let offset = group[0].offset;
        let count = group.len();
        let mut matches = literals.iter().enumerate().filter(|(_, literal)| {
            offset.is_multiple_of(literal.alignment) && text[offset..].starts_with(&literal.bytes)
        });
        let (index, first) = matches
            .next()
            .unwrap_or_else(|| panic!("unmatched literal at text offset {offset}"));
        assert!(!covered[index], "duplicate literal storage");
        covered[index] = true;
        let mut required = 1;
        let mut alignment = first.alignment;
        for (other, literal) in matches {
            assert_eq!(literal.bytes, first.bytes, "ambiguous literal prefix");
            assert_eq!(literal.consumer, first.consumer, "mixed literal consumers");
            covered[other] = true;
            alignment = alignment.max(literal.alignment);
            required += 1;
        }
        assert!(count >= required, "missing selected literal use");
        match first.consumer {
            Consumer::AddressOnly => {
                assert_eq!(count, required, "unexplained address-only reference");
                address_only += required;
            }
            Consumer::Indexed(_) | Consumer::Descriptor(_) => {
                let live = group
                    .iter()
                    .filter(|address| consumers::check(code, address, first))
                    .count();
                assert_eq!(live, required, "wrong live literal count at {offset}");
                overwritten += count - live;
                if matches!(first.consumer, Consumer::Indexed(_)) {
                    indexed += live;
                } else {
                    descriptors += live;
                }
            }
        }
        assert_eq!(
            cursor.next_multiple_of(alignment),
            offset,
            "unexpected pool layout"
        );
        assert!(text[cursor..offset].iter().all(|&byte| byte == 0));
        cursor = offset + first.bytes.len();
        bytes += first.bytes.len();
        unique += 1;
    }
    assert!(
        covered.iter().all(|&present| present),
        "missing selected literal"
    );
    assert_eq!(cursor.next_multiple_of(16), text.len());
    assert!(text[cursor..].iter().all(|&byte| byte == 0));
    eprintln!(
        "DAG image literals selected={} references={total} unique={unique} bytes={bytes} ordered={ordered} indexed={indexed} descriptors={descriptors} overwritten={overwritten} address_only={address_only}",
        literals.len()
    );
}
#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> Vec<u8> {
        // One section with two RIP-relative LEAs sharing a pool entry.
        let mut image = vec![0; 224];
        for (offset, value) in [
            (0, 0xfeedfacfu32),
            (4, 0x01000007),
            (12, 6),
            (16, 1),
            (20, 152),
            (32, 0x19),
            (36, 152),
            (64, 224),
            (80, 224),
            (92, 5),
            (96, 1),
            (136, 192),
            (144, 32),
            (152, 192),
        ] {
            image[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
        }
        image[40..46].copy_from_slice(b"__TEXT");
        image[104..110].copy_from_slice(b"__text");
        image[120..126].copy_from_slice(b"__TEXT");
        image[192..208].copy_from_slice(&[
            0x48, 0x8d, 0x05, 9, 0, 0, 0, 0x4c, 0x8d, 0x15, 2, 0, 0, 0, 0x90, 0x90,
        ]);
        image[208..212].copy_from_slice(&[4, 3, 2, 1]);
        image
    }

    #[test]
    fn byte_pool_requires_decoded_addresses_and_complete_contents() {
        let literals = [
            Literal {
                consumer: Consumer::AddressOnly,
                follows: false,
                bytes: vec![4, 3, 2, 1],
                alignment: 4,
            },
            Literal {
                consumer: Consumer::AddressOnly,
                follows: false,
                bytes: vec![4, 3, 2, 1],
                alignment: 4,
            },
        ];
        check(&fixture(), &literals);
        for offset in [
            0, 4, 12, 20, 40, 92, 136, 144, 152, 193, 195, 202, 208, 211, 223,
        ] {
            let mut changed = fixture();
            changed[offset] ^= 1;
            assert!(
                std::panic::catch_unwind(|| check(&changed, &literals)).is_err(),
                "accepted mutation at {offset}"
            );
        }
        let mut ordered = fixture();
        ordered[202] = 6;
        ordered[212..216].copy_from_slice(&[8, 7, 6, 5]);
        let sequence = [
            Literal {
                consumer: Consumer::AddressOnly,
                follows: false,
                bytes: vec![4, 3, 2, 1],
                alignment: 4,
            },
            Literal {
                consumer: Consumer::AddressOnly,
                follows: true,
                bytes: vec![8, 7, 6, 5],
                alignment: 4,
            },
        ];
        check(&ordered, &sequence);
        ordered[195] = 13;
        ordered[202] = 2;
        assert!(std::panic::catch_unwind(|| check(&ordered, &sequence)).is_err());
        let mut missing = fixture();
        missing[192..199].fill(0x90);
        assert!(std::panic::catch_unwind(|| check(&missing, &literals)).is_err());
    }
}
