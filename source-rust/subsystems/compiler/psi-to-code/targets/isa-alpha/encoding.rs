//! Physical AlphaBootstrapV5 encoding. The loader consumes raw instructions,
//! without a seed container or length prefix. See bootstrap/alpha/SEMANTICS.md.

use super::{FIRST_ARGUMENT, FIRST_STAGING, Instruction, Label, Register, ValueId};
use std::collections::BTreeMap;

const MAX_TAPE_BYTES: usize = 16_777_212;

#[derive(Default)]
pub(crate) struct Tape {
    bytes: Vec<u8>,
    offsets: BTreeMap<Label, usize>,
    fixups: Vec<(usize, Label)>,
}

impl Tape {
    pub(super) fn append(
        &mut self,
        instructions: &[Instruction],
        homes: &[(ValueId, u8)],
    ) -> Result<(), String> {
        let mut allocated = [false; super::REGISTER_COUNT];
        for &(_, number) in homes {
            if !(FIRST_ARGUMENT..FIRST_STAGING).contains(&number) {
                return Err(format!(
                    "Alpha placement assigned reserved register R{number}"
                ));
            }
            allocated[(number - FIRST_ARGUMENT) as usize] = true;
        }
        let saved = || {
            allocated
                .iter()
                .enumerate()
                .filter_map(|(index, used)| used.then_some(FIRST_ARGUMENT + index as u8))
        };
        let resolve = |register| match register {
            Register::Fixed(number) => Ok(number),
            Register::Value(value) => homes
                .binary_search_by_key(&value, |(id, _)| *id)
                .map(|index| homes[index].1)
                .map_err(|_| format!("missing Alpha register assignment for {value:?}")),
        };
        for &instruction in instructions {
            match instruction {
                Instruction::Label(label) => {
                    if self.offsets.insert(label, self.bytes.len()).is_some() {
                        return Err(format!("duplicate Alpha label {label:?}"));
                    }
                }
                Instruction::Imm(number, bits) => {
                    self.bytes.extend([0x01, resolve(number)?]);
                    self.bytes.extend(bits.to_le_bytes());
                }
                Instruction::Mov(destination, source) => {
                    let (destination, source) = (resolve(destination)?, resolve(source)?);
                    if destination != source {
                        self.bytes.extend([0x02, destination, source]);
                    }
                }
                Instruction::Add(left, right) => {
                    self.bytes.extend([0x03, resolve(left)?, resolve(right)?])
                }
                Instruction::Sub(left, right) => {
                    self.bytes.extend([0x04, resolve(left)?, resolve(right)?])
                }
                Instruction::Mul(left, right) => {
                    self.bytes.extend([0x05, resolve(left)?, resolve(right)?])
                }
                Instruction::Div(left, right) => {
                    self.bytes.extend([0x06, resolve(left)?, resolve(right)?])
                }
                Instruction::Mod(left, right) => {
                    self.bytes.extend([0x07, resolve(left)?, resolve(right)?])
                }
                Instruction::Load(left, right) => {
                    self.bytes.extend([0x0a, resolve(left)?, resolve(right)?])
                }
                Instruction::Store(left, right) => {
                    self.bytes.extend([0x0b, resolve(left)?, resolve(right)?])
                }
                Instruction::Jump(label) => self.branch(&[0x0c], label),
                Instruction::JumpZero(condition, label) => {
                    self.branch(&[0x0d, resolve(condition)?], label)
                }
                Instruction::JumpLess(left, right, label) => {
                    self.branch(&[0x0f, resolve(left)?, resolve(right)?], label)
                }
                Instruction::JumpEqual(left, right, label) => {
                    self.branch(&[0x10, resolve(left)?, resolve(right)?], label)
                }
                Instruction::Call(label) => self.branch(&[0x13], label),
                Instruction::Return => self.bytes.push(0x14),
                Instruction::Halt(number) => self.bytes.extend([0x00, resolve(number)?]),
                Instruction::Trap => self.bytes.push(0xff),
                Instruction::SaveCaller => {
                    for number in saved() {
                        self.bytes.extend([0x0b, resolve(super::FRAME)?, number]);
                        self.bytes
                            .extend([0x03, resolve(super::FRAME)?, resolve(super::STRIDE)?]);
                    }
                }
                Instruction::RestoreCaller => {
                    for number in saved().rev() {
                        self.bytes
                            .extend([0x04, resolve(super::FRAME)?, resolve(super::STRIDE)?]);
                        self.bytes.extend([0x0a, number, resolve(super::FRAME)?]);
                    }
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
