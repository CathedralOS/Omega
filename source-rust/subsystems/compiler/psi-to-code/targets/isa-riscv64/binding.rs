//! The allocator owns s1..s11. t0..t2 belong to selected operations,
//! t3..t5 reload two operands and hold a spilled result, t6 addresses large
//! offsets. Frame references use s0 so outgoing arguments can move sp.
use super::{
    Access, Alu, Bound, FP, FramedProgram, Function, Operation, Program, Register, SP, Selected,
    ZERO,
};
use allocation::{ScalarFrame, ScalarHome};
use calling_conventions::MachineRegister;
use semantic_vocabulary::ValueId;

fn physical(home: ScalarHome) -> Result<Location, String> {
    match home {
        ScalarHome::Spill(index) => Ok(Location::Spill(index)),
        ScalarHome::Register(view) => match register_environment::riscv64_register(view) {
            Some(MachineRegister::RiscvX(number)) => Ok(Location::Register(number)),
            _ => Err("invalid RV64 register allocation".into()),
        },
    }
}

#[derive(Clone, Copy)]
enum Location {
    Register(u8),
    Spill(usize),
}

struct Binder<'code> {
    code: &'code mut Vec<Bound>,
    frame: ScalarFrame,
    homes: Vec<(ValueId, Location)>,
}

pub(crate) fn bind(program: Program) -> Result<(FramedProgram, u64), String> {
    let mut code = Vec::new();
    for Function {
        machine,
        locals,
        prologue,
        blocks,
    } in program.functions
    {
        let (graph, instructions): (Vec<_>, Vec<_>) = blocks
            .into_iter()
            .map(|block| (block.allocation, block.code))
            .unzip();
        let homes = allocation::assign_scalar_homes(
            machine,
            &graph,
            register_environment::validated_riscv64_physical_register_model(),
        )?;
        let mut saved = Vec::new();
        let mut slots = 0;
        let mut locations = Vec::with_capacity(homes.len());
        for (value, home) in homes {
            let location = physical(home)?;
            match location {
                Location::Register(number) => saved.push(number),
                Location::Spill(index) => slots = slots.max(index + 1),
            }
            locations.push((value, location));
        }
        saved.sort_unstable();
        saved.dedup();
        let frame = allocation::plan_riscv64_frame(locals, slots, &saved)?;
        let mut binder = Binder {
            code: &mut code,
            frame,
            homes: locations,
        };
        for instruction in prologue
            .into_iter()
            .chain(instructions.into_iter().flatten())
        {
            binder.instruction(instruction)?;
        }
    }
    let count = code.len() as u64;
    Ok((
        FramedProgram {
            entry: program.entry,
            code,
        },
        count,
    ))
}

impl Binder<'_> {
    fn emit(&mut self, operation: Operation, destination: u8, left: u8, right: u8) {
        if operation == Operation::AddImmediate(0) && destination == left {
            return;
        }
        self.code.push(Bound {
            operation,
            destination,
            left,
            right,
        });
    }

    fn address(&mut self, base: u8, offset: i64) -> (u8, i64) {
        if (-2048..2048).contains(&offset) {
            return (base, offset);
        }
        self.emit(Operation::Constant(offset), 31, ZERO, ZERO);
        self.emit(Operation::Binary(Alu::Add), 31, base, 31);
        (31, 0)
    }

    fn adjust(&mut self, destination: u8, base: u8, offset: i64) {
        let (base, offset) = self.address(base, offset);
        self.emit(Operation::AddImmediate(offset), destination, base, ZERO);
    }

    fn stack(&mut self, load: bool, register: u8, base: u8, offset: i64) {
        let (base, offset) = self.address(base, offset);
        if load {
            self.emit(
                Operation::Load(Access::Double, offset),
                register,
                base,
                ZERO,
            );
        } else {
            self.emit(
                Operation::Store(Access::Double, offset),
                ZERO,
                base,
                register,
            );
        }
    }

    fn home(&self, register: Register) -> Result<Location, String> {
        match register {
            Register::Fixed(number) => Ok(Location::Register(number)),
            Register::Value(value) | Register::Parameter(value) => self
                .homes
                .binary_search_by_key(&value, |&(id, _)| id)
                .map(|index| self.homes[index].1)
                .map_err(|_| format!("missing RISC-V home for {value:?}")),
        }
    }

    fn relative(&self, offset: u64) -> i64 {
        offset as i64 - self.frame.size_bytes as i64
    }

    fn read(&mut self, register: Register, scratch: u8) -> Result<u8, String> {
        match self.home(register)? {
            Location::Register(number) => Ok(number),
            Location::Spill(index) => {
                self.stack(
                    true,
                    scratch,
                    FP,
                    self.relative(self.frame.spill_offsets[index]),
                );
                Ok(scratch)
            }
        }
    }

    fn instruction(&mut self, selected: Selected) -> Result<(), String> {
        let left = self.read(selected.left, 28)?;
        let right = self.read(selected.right, 29)?;
        let home = self.home(selected.destination)?;
        let destination = match home {
            Location::Register(number) => number,
            Location::Spill(_) => 30,
        };
        match selected.operation {
            Operation::Enter | Operation::Leave => {
                let entering = selected.operation == Operation::Enter;
                let size = self.frame.size_bytes as i64;
                if entering {
                    self.adjust(SP, SP, -size)
                }
                for index in 0..self.frame.saved_registers.len() {
                    let (number, offset) = self.frame.saved_registers[index];
                    self.stack(!entering, number, SP, offset as i64);
                }
                self.adjust(if entering { FP } else { SP }, SP, size);
            }
            Operation::LoadLocal(index) => self.stack(
                true,
                destination,
                FP,
                self.relative(self.frame.local_offsets[index]),
            ),
            Operation::StoreLocal(index) => self.stack(
                false,
                right,
                FP,
                self.relative(self.frame.local_offsets[index]),
            ),
            Operation::AddressLocal(index) => self.adjust(
                destination,
                FP,
                self.relative(self.frame.local_offsets[index]),
            ),
            Operation::AddImmediate(offset) => self.adjust(destination, left, offset),
            Operation::Load(access, offset) | Operation::Store(access, offset) => {
                let (base, offset) = self.address(left, offset);
                let operation = if matches!(selected.operation, Operation::Load(..)) {
                    Operation::Load(access, offset)
                } else {
                    Operation::Store(access, offset)
                };
                self.emit(operation, destination, base, right);
            }
            other => self.emit(other, destination, left, right),
        }
        if let Location::Spill(index) = home {
            self.stack(
                false,
                destination,
                FP,
                self.relative(self.frame.spill_offsets[index]),
            );
        }
        Ok(())
    }
}
