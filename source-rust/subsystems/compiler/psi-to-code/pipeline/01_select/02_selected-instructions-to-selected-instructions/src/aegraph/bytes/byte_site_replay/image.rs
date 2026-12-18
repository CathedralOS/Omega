// Support for `byte_site_replay`: decodes the `__TEXT,__text` section of a
// direct x86-64 Mach-O dylib and checks that every RIP-relative `lea` and
// literal-pool payload matches the selected literal census.
use iced_x86::{Code, Decoder, DecoderOptions, Instruction, Register};

#[path = "image/consumers.rs"]
mod consumers;
#[path = "image/group.rs"]
mod group;
#[path = "image/index.rs"]
mod index;
pub(super) use index::{Calculation, Inputs, Update};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Consumer {
    Indexed(usize),                          // Element width in bytes (`1`, `4`, or `8`)
    Descriptor(usize),                       // Byte-view length materialized on the stack
    Loop { length: usize, position: usize }, // Grouped byte-loop consumer and selected site index
    Views { length: usize, uses: usize },    // Grouped stack-view consumers and expected slot count
}

pub(super) struct Literal {
    pub(super) calculation: Option<Calculation>, // Index provenance check for 4/8-byte indexed loads
    pub(super) consumer: Consumer,
    pub(super) follows: bool, // True when contiguous with the preceding selected `ImageAddress`
    pub(super) bytes: Vec<u8>, // Exact little-endian payload expected in the pool
    pub(super) alignment: usize, // Required byte alignment in `__text`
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
    offset: usize,      // Pool byte offset inside `__text`
    start: usize,       // Byte offset of the `lea` instruction in `__text`
    end: usize,         // Byte offset immediately after the `lea`
    register: Register, // Destination GPR holding the literal base pointer
}

// A content census alone cannot distinguish two swapped addresses.
// Bind consecutive selections to a unique consecutive instruction run.
fn ordered_runs(
    text: &[u8],
    rows: &[Instruction],
    literals: &[Literal],
    references: &[Reference],
) -> usize {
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
            group::check(rows, window, group);
            count += group.len();
        } else {
            assert!(
                matches!(
                    group[0].consumer,
                    Consumer::Indexed(_) | Consumer::Descriptor(_)
                ),
                "ungrouped array consumer"
            );
        }
        start = end;
    }
    count
}

// Direct images append the literal pool to code. Decode instructions,
// including alignment padding, up to the earliest referenced pool byte.
fn addresses(text: &[u8]) -> (Vec<Reference>, Vec<Instruction>) {
    let mut rows = Vec::new();
    let mut decoder = Decoder::new(64, text, DecoderOptions::NONE);
    let mut limit = text.len();
    let mut addresses = Vec::new();
    while decoder.position() < limit {
        let instruction = decoder.decode();
        rows.push(instruction);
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
    (addresses, rows)
}
pub(super) fn check(image: &[u8], literals: &[Literal]) {
    let text = text_section(image);
    let (mut references, rows) = addresses(text);
    let mut flow = index::Flow::new(&rows);
    let ordered = ordered_runs(text, &rows, literals, &references);
    let total = references.len();
    references.sort_unstable_by_key(|reference| (reference.offset, reference.start));
    let mut covered = vec![false; literals.len()];
    let mut cursor = references[0].offset;
    let code = &text[..cursor];
    let mut masked = 0;
    let mut joined = 0;
    let mut direct_rows = 0;
    let mut loop_entries = 0;
    let mut indexed = 0;
    let mut descriptors = 0;
    let mut overwritten = 0;
    let mut loops = 0;
    let mut views = 0;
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
        let mut calculations = vec![first.calculation];
        let mut alignment = first.alignment;
        for (other, literal) in matches {
            assert_eq!(literal.bytes, first.bytes, "ambiguous literal prefix");
            calculations.push(literal.calculation);
            assert_eq!(literal.consumer, first.consumer, "mixed literal consumers");
            covered[other] = true;
            alignment = alignment.max(literal.alignment);
        }
        let required = calculations.len();
        assert!(count >= required, "missing selected literal use");
        match first.consumer {
            Consumer::Loop { .. } => {
                assert_eq!(count, required);
                loops += required;
            }
            Consumer::Views { .. } => {
                assert_eq!(count, required);
                views += required;
            }
            Consumer::Indexed(_) | Consumer::Descriptor(_) => {
                let live = group
                    .iter()
                    .filter_map(|address| consumers::check(code, address, first))
                    .enumerate()
                    .inspect(|&(ordinal, end)| {
                        if let Some(calculation) = calculations[ordinal] {
                            flow.check(end, calculation);
                            if matches!(calculation, Calculation::Mask { .. }) {
                                masked += 1;
                            }
                            if let Calculation::Bias { parameter, .. } = calculation {
                                match parameter {
                                    Inputs::Joined { .. } => joined += 1,
                                    Inputs::Row { .. } => direct_rows += 1,
                                    Inputs::Loop { .. } => loop_entries += 1,
                                }
                            }
                        }
                    })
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
        "DAG image difference_addresses joined={joined} direct_rows={direct_rows} loop_entries={loop_entries} checked_loop_invariants={loop_entries} masked_sources={masked} guarded_stores={masked}"
    );
    eprintln!(
        "DAG image literals selected={} references={total} unique={unique} bytes={bytes} ordered={ordered} indexed={indexed} descriptors={descriptors} overwritten={overwritten} loops={loops} views={views}",
        literals.len()
    );
}
#[cfg(test)]
mod tests {
    use super::*;

    fn fixture() -> Vec<u8> {
        // One section with two RIP-relative LEAs sharing a pool entry.
        let mut image = vec![0; 256];
        for (offset, value) in [
            (0, 0xfeedfacfu32),
            (4, 0x01000007),
            (12, 6),
            (16, 1),
            (20, 152),
            (32, 0x19),
            (36, 152),
            (64, 256),
            (80, 256),
            (92, 5),
            (96, 1),
            (136, 192),
            (144, 64),
            (152, 192),
        ] {
            image[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
        }
        image[40..46].copy_from_slice(b"__TEXT");
        image[104..110].copy_from_slice(b"__text");
        image[120..126].copy_from_slice(b"__TEXT");
        image[192..240].copy_from_slice(&[
            0x48, 0x8d, 0x05, 41, 0, 0, 0, 0x4c, 0x8d, 0x15, 34, 0, 0, 0,
            // Two stack views, each with its own pointer and length.
            0xb9, 4, 0, 0, 0, 0x48, 0x89, 0x44, 0x24, 8, 0x48, 0x89, 0x4c, 0x24, 16, 0xb9, 4, 0, 0,
            0, 0x4c, 0x89, 0x54, 0x24, 24, 0x48, 0x89, 0x4c, 0x24, 32, 0xc3, 0x90, 0x90, 0x90,
        ]);
        image[240..244].copy_from_slice(&[4, 3, 2, 1]);
        image
    }

    #[test]
    fn byte_pool_requires_decoded_addresses_and_complete_contents() {
        let literals = [
            Literal {
                calculation: None,
                consumer: Consumer::Views { length: 4, uses: 1 },
                follows: false,
                bytes: vec![4, 3, 2, 1],
                alignment: 1,
            },
            Literal {
                calculation: None,
                consumer: Consumer::Views { length: 4, uses: 1 },
                follows: true,
                bytes: vec![4, 3, 2, 1],
                alignment: 1,
            },
        ];
        check(&fixture(), &literals);
        for offset in [
            0, 4, 12, 20, 40, 92, 136, 144, 152, 193, 195, 202, 207, 213, 220, 222, 228, 235, 240,
            243, 255,
        ] {
            let mut changed = fixture();
            changed[offset] ^= 1;
            assert!(
                std::panic::catch_unwind(|| check(&changed, &literals)).is_err(),
                "accepted mutation at {offset}"
            );
        }
        let mut ordered = fixture();
        ordered[202] = 38;
        ordered[244..248].copy_from_slice(&[8, 7, 6, 5]);
        let sequence = [
            Literal {
                calculation: None,
                consumer: Consumer::Views { length: 4, uses: 1 },
                follows: false,
                bytes: vec![4, 3, 2, 1],
                alignment: 1,
            },
            Literal {
                calculation: None,
                consumer: Consumer::Views { length: 4, uses: 1 },
                follows: true,
                bytes: vec![8, 7, 6, 5],
                alignment: 1,
            },
        ];
        check(&ordered, &sequence);
        ordered[195] = 45;
        ordered[202] = 34;
        assert!(std::panic::catch_unwind(|| check(&ordered, &sequence)).is_err());
        let mut missing = fixture();
        missing[192..199].fill(0x90);
        assert!(std::panic::catch_unwind(|| check(&missing, &literals)).is_err());
    }
}
