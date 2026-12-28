// We encode per-target import jump stubs and ELF lazy-resolver trampolines into
// raw instruction templates paired with their symbolic relocation operands.
use machine_code::import_code::{
    EncodedImport, EncodedImportBody, EncodedImportProgram, ImportOperand,
    ImportOperandKind as Kind, ImportOperandTarget as Target,
};
use physical_recipes::imports::{ImportRecipe, PhysicalImportProgram};
fn operand(offset: usize, kind: Kind, target: Target) -> ImportOperand {
    ImportOperand {
        offset,
        kind,
        target,
    }
}

const fn words_bytes<const W: usize, const B: usize>(words: [u32; W]) -> [u8; B] {
    assert!(W * 4 == B);
    let mut output_bytes = [0u8; B];
    let mut index = 0;
    while index < W {
        let bytes = words[index].to_le_bytes();
        let base = index * 4;
        output_bytes[base] = bytes[0];
        output_bytes[base + 1] = bytes[1];
        output_bytes[base + 2] = bytes[2];
        output_bytes[base + 3] = bytes[3];
        index += 1;
    }
    output_bytes
}

const AARCH64_INDIRECT_BYTES: [u8; 12] = words_bytes([0x9000_0010, 0xf940_0210, 0xd61f_0200]);
const AARCH64_ELF_ENTRY_BYTES: [u8; 16] =
    words_bytes([0x9000_0010, 0xf940_0211, 0x9100_0210, 0xd61f_0220]);
const AARCH64_ELF_RESOLVER_BYTES: [u8; 32] = words_bytes([
    0xa9bf_7bf0,
    0x9000_0010,
    0xf940_0211,
    0x9100_0210,
    0xd61f_0220,
    0xd503_201f,
    0xd503_201f,
    0xd503_201f,
]);

pub fn encode_import_program<Origin>(plan: PhysicalImportProgram<Origin>) -> EncodedImportProgram {
    let target = plan.target();
    let (body, resolver) = match plan.recipe() {
        ImportRecipe::X86Indirect => (
            EncodedImportBody {
                resources: plan.entry_resources().clone(),
                bytes: vec![0xff, 0x25, 0, 0, 0, 0],
                operands: vec![operand(2, Kind::X86Relative32, Target::BindingSlot)],
            },
            None,
        ),
        ImportRecipe::Aarch64Indirect => (
            EncodedImportBody {
                resources: plan.entry_resources().clone(),
                bytes: AARCH64_INDIRECT_BYTES.to_vec(),
                operands: vec![
                    operand(0, Kind::Aarch64Page21, Target::BindingSlot),
                    // `ldr x16, [x16, #imm12]` scales its 12-bit offset by 8 bytes (`scale: 3`).
                    operand(
                        4,
                        Kind::Aarch64PageOffset12 { scale: 3 },
                        Target::BindingSlot,
                    ),
                ],
            },
            None,
        ),
        ImportRecipe::X86Elf => (
            EncodedImportBody {
                resources: plan.entry_resources().clone(),
                bytes: vec![0xff, 0x25, 0, 0, 0, 0, 0x68, 0, 0, 0, 0, 0xe9, 0, 0, 0, 0],
                operands: vec![
                    operand(2, Kind::X86Relative32, Target::BindingSlot),
                    operand(7, Kind::X86SignedOrdinal32, Target::BindingOrdinal),
                    operand(12, Kind::X86Relative32, Target::ResolverEntry),
                ],
            },
            Some(EncodedImportBody {
                resources: plan
                    .resolver_resources()
                    .cloned()
                    .expect("ELF physical resolver"),
                bytes: vec![
                    0xff, 0x35, 0, 0, 0, 0, 0xff, 0x25, 0, 0, 0, 0, 0x0f, 0x1f, 0x40, 0,
                ],
                operands: vec![
                    operand(2, Kind::X86Relative32, Target::LoaderContext),
                    operand(8, Kind::X86Relative32, Target::LoaderResolver),
                ],
            }),
        ),
        ImportRecipe::Aarch64Elf => (
            EncodedImportBody {
                resources: plan.entry_resources().clone(),
                bytes: AARCH64_ELF_ENTRY_BYTES.to_vec(),
                operands: vec![
                    operand(0, Kind::Aarch64Page21, Target::BindingSlot),
                    // `ldr x17, [x16, #imm12]` scales its offset by 8 bytes (`scale: 3`),
                    // while `add x16, x16, #imm12` uses an unscaled byte offset (`scale: 0`).
                    operand(
                        4,
                        Kind::Aarch64PageOffset12 { scale: 3 },
                        Target::BindingSlot,
                    ),
                    operand(
                        8,
                        Kind::Aarch64PageOffset12 { scale: 0 },
                        Target::BindingSlot,
                    ),
                ],
            },
            Some(EncodedImportBody {
                resources: plan
                    .resolver_resources()
                    .cloned()
                    .expect("ELF physical resolver"),
                bytes: AARCH64_ELF_RESOLVER_BYTES.to_vec(),
                operands: vec![
                    operand(4, Kind::Aarch64Page21, Target::LoaderResolver),
                    operand(
                        8,
                        Kind::Aarch64PageOffset12 { scale: 3 },
                        Target::LoaderResolver,
                    ),
                    operand(
                        12,
                        Kind::Aarch64PageOffset12 { scale: 0 },
                        Target::LoaderResolver,
                    ),
                ],
            }),
        ),
        ImportRecipe::Empty => return EncodedImportProgram::empty(target),
    };
    let raw_imports = plan.into_imports();
    let count = raw_imports.len();
    let mut body = Some(body);
    let mut imports = Vec::with_capacity(count);
    for (index, identity) in raw_imports.into_iter().enumerate() {
        let entry_body = if index + 1 == count {
            body.take().expect("template body moved once")
        } else {
            body.as_ref().expect("template body present").clone()
        };
        imports.push(EncodedImport {
            identity,
            body: entry_body,
        });
    }
    EncodedImportProgram {
        target,
        resolver,
        imports,
    }
}
