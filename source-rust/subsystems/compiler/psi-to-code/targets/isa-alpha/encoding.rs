//! Physical AlphaBootstrapV5 encoding. The loader consumes raw instructions,
//! without a seed container or length prefix. See bootstrap/alpha/SEMANTICS.md.

use super::{Instruction, Label, Register};
use std::collections::BTreeMap;

const MAX_TAPE_BYTES: usize = 16_777_212;

#[derive(Default)]
pub(crate) struct Tape {
    bytes: Vec<u8>,
    offsets: BTreeMap<Label, usize>,
    fixups: Vec<(usize, Label)>,
}

fn physical(register: Register) -> Result<u8, String> {
    match register {
        Register::Fixed(number) => Ok(number),
        Register::Value(value) => Err(format!(
            "unbound Alpha register {value:?} reached the encoder"
        )),
    }
}

impl Tape {
    pub(crate) fn append(&mut self, instructions: &[Instruction]) -> Result<(), String> {
        for &instruction in instructions {
            match instruction {
                Instruction::Label(label) => {
                    if self.offsets.insert(label, self.bytes.len()).is_some() {
                        return Err(format!("duplicate Alpha label {label:?}"));
                    }
                }
                Instruction::Imm(number, bits) => {
                    self.bytes.extend([0x01, physical(number)?]);
                    self.bytes.extend(bits.to_le_bytes());
                }
                Instruction::Mov(destination, source) => {
                    self.bytes
                        .extend([0x02, physical(destination)?, physical(source)?]);
                }
                Instruction::Add(left, right) => {
                    self.bytes.extend([0x03, physical(left)?, physical(right)?])
                }
                Instruction::Sub(left, right) => {
                    self.bytes.extend([0x04, physical(left)?, physical(right)?])
                }
                Instruction::Mul(left, right) => {
                    self.bytes.extend([0x05, physical(left)?, physical(right)?])
                }
                Instruction::Div(left, right) => {
                    self.bytes.extend([0x06, physical(left)?, physical(right)?])
                }
                Instruction::Mod(left, right) => {
                    self.bytes.extend([0x07, physical(left)?, physical(right)?])
                }
                Instruction::Load(left, right) => {
                    self.bytes.extend([0x0a, physical(left)?, physical(right)?])
                }
                Instruction::Store(left, right) => {
                    self.bytes.extend([0x0b, physical(left)?, physical(right)?])
                }
                Instruction::Jump(label) => self.branch(&[0x0c], label),
                Instruction::JumpZero(condition, label) => {
                    self.branch(&[0x0d, physical(condition)?], label)
                }
                Instruction::JumpLess(left, right, label) => {
                    self.branch(&[0x0f, physical(left)?, physical(right)?], label)
                }
                Instruction::JumpEqual(left, right, label) => {
                    self.branch(&[0x10, physical(left)?, physical(right)?], label)
                }
                Instruction::Call(label) => self.branch(&[0x13], label),
                Instruction::Return => self.bytes.push(0x14),
                Instruction::Halt(number) => self.bytes.extend([0x00, physical(number)?]),
                Instruction::Trap => self.bytes.push(0xff),
                Instruction::EnterFrame
                | Instruction::LeaveFrame
                | Instruction::LocalAddress(_) => {
                    return Err(format!(
                        "unbound Alpha frame operation {instruction:?} reached the encoder"
                    ));
                }
            }
            if self.bytes.len() > MAX_TAPE_BYTES {
                return Err("Alpha tape exceeds the seed loader limit".into());
            }
        }
        Ok(())
    }

    fn branch(&mut self, header: &[u8], target: Label) {
        self.bytes.extend_from_slice(header);
        self.fixups.push((self.bytes.len(), target));
        self.bytes.extend([0; 8]);
    }

    pub(crate) fn finish(mut self) -> Result<Vec<u8>, String> {
        for (index, label) in self.fixups {
            let offset = self
                .offsets
                .get(&label)
                .ok_or_else(|| format!("unresolved Alpha label {label:?}"))?;
            self.bytes[index..index + 8].copy_from_slice(&(*offset as u64).to_le_bytes());
        }
        Ok(self.bytes)
    }
}
