// Binds symbolic Alpha instructions to physical registers and upward-growing
// `R1`-relative frame slots, inserting spill loads/stores via `R6..R8`.

use allocation::{ScalarFrame, ScalarHome};
use calling_conventions::{
    ALPHA_ALLOCATABLE_REGISTERS, ALPHA_CALLEE_SAVED_REGISTERS, MachineRegister,
};
use register_environment::alpha_register;

use super::{
    FRAME, Instruction, Register, Register::Fixed, ValueId, WORD_BYTES, selection::SCRATCH,
};

// Selection uses R3..5. A two-address instruction can consume two spilled
// operands while the address calculation needs a third temporary register.
const LEFT: Register = Fixed(6);
const RIGHT: Register = Fixed(7);
const ADDRESS: Register = Fixed(8);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Location {
    Physical(u8),
    Slot(u64),
}

struct Binding<'frame> {
    frame: &'frame ScalarFrame,
    homes: &'frame mut Vec<(ValueId, Location)>, // Sorted by `ValueId` for binary-search lookup.
    code: &'frame mut Vec<Instruction>,
}

#[derive(Default)]
pub(crate) struct BindingScratch(Vec<(ValueId, Location)>);

#[cfg(test)]
pub(crate) fn bind(
    code: &[Instruction],
    homes: &[(ValueId, ScalarHome)],
    frame: &ScalarFrame,
) -> Result<Vec<Instruction>, String> {
    let mut output = Vec::new();
    bind_into(
        code,
        homes,
        frame,
        &mut BindingScratch::default(),
        &mut output,
    )?;
    Ok(output)
}

pub(crate) fn bind_into(
    code: &[Instruction],
    homes: &[(ValueId, ScalarHome)],
    frame: &ScalarFrame,
    scratch: &mut BindingScratch,
    output: &mut Vec<Instruction>,
) -> Result<(), String> {
    if !frame.size_bytes.is_multiple_of(16) {
        return Err("unaligned Alpha frame size".into());
    }
    for &(number, offset) in &frame.saved_registers {
        if !ALPHA_CALLEE_SAVED_REGISTERS.contains(&number) {
            return Err(format!("cannot save R{number} in an Alpha callee frame"));
        }
        check_offset(frame, offset)?;
    }
    scratch.0.clear();
    scratch
        .0
        .shrink_to((256 * 1024) / size_of::<(ValueId, Location)>());
    scratch.0.reserve(homes.len());
    output.reserve(code.len());
    let mut binding = Binding {
        frame,
        homes: &mut scratch.0,
        code: output,
    };
    for (value, home) in homes {
        let location = match home {
            ScalarHome::Register(view) => {
                let Some(MachineRegister::Alpha(number)) = alpha_register(*view) else {
                    return Err(format!("invalid Alpha register view {view:?}"));
                };
                if !ALPHA_ALLOCATABLE_REGISTERS.contains(&number) {
                    return Err(format!(
                        "Alpha placement assigned reserved register R{number}"
                    ));
                }
                Location::Physical(number)
            }
            ScalarHome::Spill(slot) => {
                let offset = frame
                    .spill_offset(*slot)
                    .ok_or_else(|| format!("missing Alpha spill slot {slot}"))?;
                check_offset(frame, offset)?;
                Location::Slot(offset)
            }
        };
        binding.homes.push((*value, location));
    }
    for &instruction in code {
        binding.lower(instruction)?;
    }
    Ok(())
}

fn check_offset(frame: &ScalarFrame, offset: u64) -> Result<(), String> {
    if offset >= frame.size_bytes || !offset.is_multiple_of(WORD_BYTES) {
        return Err(format!("invalid Alpha frame offset {offset}"));
    }
    Ok(())
}

impl Binding<'_> {
    fn location(&self, register: Register) -> Result<Location, String> {
        match register {
            Fixed(number) => Ok(Location::Physical(number)),
            Register::Value(value) => self
                .homes
                .binary_search_by_key(&value, |(id, _)| *id)
                .map(|index| self.homes[index].1)
                .map_err(|_| format!("missing Alpha home for {value:?}")),
        }
    }

    fn address(&mut self, destination: Register, offset: u64) {
        // Frame offsets are measured from the bottom, while R1 points just
        // past the top. Alpha ADD wraps, so encode the negative displacement.
        let displacement = offset.wrapping_sub(self.frame.size_bytes);
        self.code.extend([
            Instruction::Imm(destination, displacement),
            Instruction::Add(destination, FRAME),
        ]);
    }

    fn load(&mut self, destination: Register, offset: u64) {
        self.address(ADDRESS, offset);
        self.code.push(Instruction::Load(destination, ADDRESS));
    }

    fn store(&mut self, offset: u64, source: Register) {
        self.address(ADDRESS, offset);
        self.code.push(Instruction::Store(ADDRESS, source));
    }

    fn enter_frame(&mut self) {
        if self.frame.size_bytes != 0 {
            self.code.extend([
                Instruction::Imm(ADDRESS, self.frame.size_bytes),
                Instruction::Add(FRAME, ADDRESS),
            ]);
        }
        let frame = self.frame;
        for &(number, offset) in &frame.saved_registers {
            self.store(offset, Fixed(number));
        }
    }

    fn leave_frame(&mut self) {
        // R0 and the outgoing argument registers are already populated here.
        let frame = self.frame;
        for &(number, offset) in frame.saved_registers.iter().rev() {
            self.load(Fixed(number), offset);
        }
        if self.frame.size_bytes != 0 {
            self.code.extend([
                Instruction::Imm(ADDRESS, self.frame.size_bytes),
                Instruction::Sub(FRAME, ADDRESS),
            ]);
        }
    }

    fn read(&mut self, register: Register, temporary: Register) -> Result<Register, String> {
        match self.location(register)? {
            Location::Physical(number) => Ok(Fixed(number)),
            Location::Slot(offset) => {
                self.load(temporary, offset);
                Ok(temporary)
            }
        }
    }

    fn write(
        &mut self,
        destination: Register,
        instruction: impl FnOnce(Register) -> Instruction,
    ) -> Result<(), String> {
        match self.location(destination)? {
            Location::Physical(number) => self.code.push(instruction(Fixed(number))),
            Location::Slot(offset) => {
                self.code.push(instruction(LEFT));
                self.store(offset, LEFT);
            }
        }
        Ok(())
    }

    fn copy(&mut self, destination: Register, source: Register) -> Result<(), String> {
        let target = self.location(destination)?;
        let origin = self.location(source)?;
        if target == origin {
            return Ok(());
        }
        match (target, origin) {
            (Location::Physical(to), Location::Physical(from)) => {
                self.code.push(Instruction::Mov(Fixed(to), Fixed(from)));
            }
            (Location::Physical(to), Location::Slot(offset)) => self.load(Fixed(to), offset),
            (Location::Slot(offset), Location::Physical(from)) => self.store(offset, Fixed(from)),
            (Location::Slot(to), Location::Slot(from)) => {
                self.load(LEFT, from);
                self.store(to, LEFT);
            }
        }
        Ok(())
    }

    fn arithmetic(
        &mut self,
        destination: Register,
        source: Register,
        instruction: fn(Register, Register) -> Instruction,
    ) -> Result<(), String> {
        let left = self.read(destination, LEFT)?;
        let right = self.read(source, RIGHT)?;
        self.code.push(instruction(left, right));
        if let Location::Slot(offset) = self.location(destination)? {
            self.store(offset, left);
        }
        Ok(())
    }

    fn lower(&mut self, instruction: Instruction) -> Result<(), String> {
        use Instruction::*;
        match instruction {
            EnterFrame => self.enter_frame(),
            LeaveFrame => self.leave_frame(),
            LocalAddress(index) => {
                let offset = self
                    .frame
                    .local_offset(index)
                    .ok_or_else(|| format!("missing Alpha local slot {index}"))?;
                check_offset(self.frame, offset)?;
                self.address(SCRATCH, offset);
            }
            IncomingStackAddress(stack_byte_offset) => {
                // Outgoing caller stack arguments sit immediately below this
                // callee's frame (`R1 - frame_size - 8 - offset`).
                let displacement = 0u64
                    .wrapping_sub(self.frame.size_bytes)
                    .wrapping_sub(WORD_BYTES)
                    .wrapping_sub(stack_byte_offset);
                self.code.extend([
                    Instruction::Imm(SCRATCH, displacement),
                    Instruction::Add(SCRATCH, FRAME),
                ]);
            }
            Imm(destination, bits) => self.write(destination, |target| Imm(target, bits))?,
            LiteralAddress(destination) => self.write(destination, LiteralAddress)?,
            LiteralBytes { .. } => self.code.push(instruction),
            Mov(destination, source) => self.copy(destination, source)?,
            Add(destination, source) => self.arithmetic(destination, source, Add)?,
            Sub(destination, source) => self.arithmetic(destination, source, Sub)?,
            Mul(destination, source) => self.arithmetic(destination, source, Mul)?,
            Div(destination, source) => self.arithmetic(destination, source, Div)?,
            Mod(destination, source) => self.arithmetic(destination, source, Mod)?,
            LoadByte(destination, address) => {
                let address = self.read(address, RIGHT)?;
                self.write(destination, |target| LoadByte(target, address))?;
            }
            StoreByte(address, source) => {
                let address = self.read(address, LEFT)?;
                let source = self.read(source, RIGHT)?;
                self.code.push(StoreByte(address, source));
            }
            Load(destination, address) => {
                let address = self.read(address, RIGHT)?;
                self.write(destination, |target| Load(target, address))?;
            }
            Store(address, source) => {
                let address = self.read(address, LEFT)?;
                let source = self.read(source, RIGHT)?;
                self.code.push(Store(address, source));
            }
            JumpZero(condition, target) => {
                let condition = self.read(condition, LEFT)?;
                self.code.push(JumpZero(condition, target));
            }
            JumpLess(left, right, target) | JumpEqual(left, right, target) => {
                let left = self.read(left, LEFT)?;
                let right = self.read(right, RIGHT)?;
                self.code.push(if matches!(instruction, JumpLess(..)) {
                    JumpLess(left, right, target)
                } else {
                    JumpEqual(left, right, target)
                });
            }
            Read(destination) => self.write(destination, Read)?,
            Write(source) => {
                let source = self.read(source, LEFT)?;
                self.code.push(Write(source));
            }
            Halt(result) => {
                let result = self.read(result, LEFT)?;
                self.code.push(Halt(result));
            }
            Label(_) | Call(_) | Jump(_) | Return | Trap => self.code.push(instruction),
        }
        Ok(())
    }
}
