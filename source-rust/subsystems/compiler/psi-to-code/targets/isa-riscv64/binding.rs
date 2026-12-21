// Binds RV64GC virtual values to allocated registers or spill slots and
// expands frame prologues, epilogues, and large offsets into physical
// instructions.
//
// Register reservation: allocator owns integer `s1..s11` and float `fs0..fs11`;
// selection owns `t0..t2` and `ft0..ft2`; this binder uses `t3..t5` (`x28..x30`)
// and `ft3..ft5` (`f3..f5`, plus `ft6`/`f6` for 3-source FMA) for spill
// reload/writeback, and `t6` (`x31`) for out-of-range 12-bit offsets. Frame
// accesses anchor on `s0` (`FP`) so outgoing stack arguments can adjust `sp`.

use super::{
    Access, Alu, Bound, FP, FloatBinaryOp, FloatPrecision, FramedProgram, Function, Operation,
    Program, Register, RoundingMode, SP, Selected, ZERO,
};
use allocation::{Riscv64Frame, ScalarHome};
use calling_conventions::MachineRegister;
use semantic_vocabulary::ValueId;

#[derive(Clone, Copy)]
enum Location {
    IntRegister(u8),
    FloatRegister(u8),
    VectorRegister(u8),
    IntSpill(usize),
    FloatSpill(usize),
}

fn physical_int(home: ScalarHome) -> Result<Location, String> {
    match home {
        ScalarHome::Spill(index) => Ok(Location::IntSpill(index)),
        ScalarHome::Register(view) => match register_environment::riscv64_register(view) {
            Some(MachineRegister::RiscvX(number)) => Ok(Location::IntRegister(number)),
            _ => Err("invalid RV64 integer register allocation".into()),
        },
    }
}

fn physical_float(home: ScalarHome, spill_base: usize) -> Result<Location, String> {
    match home {
        ScalarHome::Spill(index) => Ok(Location::FloatSpill(spill_base + index)),
        ScalarHome::Register(view) => match register_environment::riscv64_register(view) {
            Some(MachineRegister::RiscvF(number)) => Ok(Location::FloatRegister(number)),
            _ => Err("invalid RV64 float register allocation".into()),
        },
    }
}

struct Binder<'code> {
    code: &'code mut Vec<Bound>,
    frame: Riscv64Frame,
    homes: Vec<(ValueId, Location)>, // Sorted by `ValueId` for binary search in `home`.
}

fn collect_register_mask(mut mask: u32) -> Vec<u8> {
    let mut registers = Vec::with_capacity(mask.count_ones() as usize);
    while mask != 0 {
        let register = mask.trailing_zeros() as u8;
        registers.push(register);
        mask &= mask - 1;
    }
    registers
}

pub(crate) fn bind(program: Program) -> Result<(FramedProgram, u64), String> {
    let physical_model = register_environment::validated_riscv64_physical_register_model();
    let mut code = Vec::new();
    for Function {
        machine,
        local_layouts,
        float_values,
        prologue,
        blocks,
    } in program.functions
    {
        let mut int_graph = Vec::with_capacity(blocks.len());
        let mut float_graph = Vec::with_capacity(blocks.len());
        let mut instructions = Vec::with_capacity(blocks.len());
        for block in blocks {
            int_graph.push(block.int_allocation);
            float_graph.push(block.float_allocation);
            instructions.push(block.code);
        }

        let int_homes =
            allocation::assign_scalar_homes_for_class(machine, &int_graph, physical_model, 0)?;
        let float_homes = if float_values.is_empty() {
            Vec::new()
        } else {
            allocation::assign_scalar_homes_for_class(machine, &float_graph, physical_model, 1)?
        };

        let mut saved_int_mask = 0u32;
        let mut int_slots = 0usize;
        let mut locations = Vec::with_capacity(int_homes.len() + float_homes.len());
        for (value, home) in int_homes {
            let location = physical_int(home)?;
            match location {
                Location::IntRegister(number) => saved_int_mask |= 1u32 << number,
                Location::IntSpill(index) => int_slots = int_slots.max(index + 1),
                Location::FloatRegister(_)
                | Location::FloatSpill(_)
                | Location::VectorRegister(_) => {
                    unreachable!()
                }
            }
            locations.push((value, location));
        }

        let mut saved_float_mask = 0u32;
        let mut total_slots = int_slots;
        for (value, home) in float_homes {
            let location = physical_float(home, int_slots)?;
            match location {
                Location::FloatRegister(number) => saved_float_mask |= 1u32 << number,
                Location::FloatSpill(index) => total_slots = total_slots.max(index + 1),
                Location::IntRegister(_) | Location::IntSpill(_) | Location::VectorRegister(_) => {
                    unreachable!()
                }
            }
            locations.push((value, location));
        }
        if !locations.is_sorted_by_key(|&(value, _)| value) {
            locations.sort_unstable_by_key(|&(value, _)| value);
        }
        let saved_int = collect_register_mask(saved_int_mask);
        let saved_float = collect_register_mask(saved_float_mask);

        let frame = allocation::plan_riscv64_frame_extended(
            &local_layouts,
            total_slots,
            &saved_int,
            &saved_float,
        )?;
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
            publication: program.publication,
            entry: program.entry,
            code,
            data: program.data,
        },
        count,
    ))
}

impl Binder<'_> {
    fn emit(&mut self, operation: Operation, destination: u8, left: u8, right: u8, third: u8) {
        // Drop self-moves (`addi r, r, 0` and `fsgnj.d f, f, f`) produced when
        // a virtual value lands in the same physical register as its copy source.
        if operation == Operation::AddImmediate(0) && destination == left {
            return;
        }
        if operation
            == Operation::FloatBinary(
                FloatPrecision::Double,
                FloatBinaryOp::SignInject,
                RoundingMode::NearestEven,
            )
            && destination == left
            && destination == right
        {
            return;
        }
        self.code.push(Bound {
            operation,
            destination,
            left,
            right,
            third,
        });
    }

    fn address(&mut self, base: u8, offset: i64) -> (u8, i64) {
        if (-2048..2048).contains(&offset) {
            return (base, offset);
        }
        self.emit(Operation::Constant(offset), 31, ZERO, ZERO, ZERO);
        self.emit(Operation::Binary(Alu::Add), 31, base, 31, ZERO);
        (31, 0)
    }

    fn adjust(&mut self, destination: u8, base: u8, offset: i64) {
        let (base, offset) = self.address(base, offset);
        self.emit(
            Operation::AddImmediate(offset),
            destination,
            base,
            ZERO,
            ZERO,
        );
    }

    fn stack_int(&mut self, load: bool, register: u8, base: u8, offset: i64) {
        let (base, offset) = self.address(base, offset);
        if load {
            self.emit(
                Operation::Load(Access::Double, offset),
                register,
                base,
                ZERO,
                ZERO,
            );
        } else {
            self.emit(
                Operation::Store(Access::Double, offset),
                ZERO,
                base,
                register,
                ZERO,
            );
        }
    }

    fn stack_float(&mut self, load: bool, register: u8, base: u8, offset: i64) {
        let (base, offset) = self.address(base, offset);
        if load {
            self.emit(
                Operation::FloatLoad(FloatPrecision::Double, offset),
                register,
                base,
                ZERO,
                ZERO,
            );
        } else {
            self.emit(
                Operation::FloatStore(FloatPrecision::Double, offset),
                ZERO,
                base,
                register,
                ZERO,
            );
        }
    }

    fn home(&self, register: Register) -> Result<Location, String> {
        match register {
            Register::Fixed(number) => Ok(Location::IntRegister(number)),
            Register::FixedFloat(number) => Ok(Location::FloatRegister(number)),
            Register::FixedVector(number) => Ok(Location::VectorRegister(number)),
            Register::Value(value) | Register::Parameter(value) => self
                .homes
                .binary_search_by_key(&value, |&(id, _)| id)
                .map(|index| self.homes[index].1)
                .map_err(|_| format!("missing RISC-V home for {value:?}")),
        }
    }

    // `FP` points to the top of the frame while slot offsets measure up from
    // the frame bottom, so `FP`-relative displacements are negative.
    fn relative(&self, offset: u64) -> i64 {
        offset as i64 - self.frame.size_bytes as i64
    }

    fn read(
        &mut self,
        register: Register,
        int_scratch: u8,
        float_scratch: u8,
    ) -> Result<u8, String> {
        match self.home(register)? {
            Location::IntRegister(number)
            | Location::FloatRegister(number)
            | Location::VectorRegister(number) => Ok(number),
            Location::IntSpill(index) => {
                self.stack_int(
                    true,
                    int_scratch,
                    FP,
                    self.relative(self.frame.spill_offsets[index]),
                );
                Ok(int_scratch)
            }
            Location::FloatSpill(index) => {
                self.stack_float(
                    true,
                    float_scratch,
                    FP,
                    self.relative(self.frame.spill_offsets[index]),
                );
                Ok(float_scratch)
            }
        }
    }

    fn instruction(&mut self, selected: Selected) -> Result<(), String> {
        let left = self.read(selected.left, 28, 3)?;
        let right = self.read(selected.right, 29, 4)?;
        let third = self.read(selected.third, 28, 6)?;
        let home = self.home(selected.destination)?;
        let destination = match home {
            Location::IntRegister(number)
            | Location::FloatRegister(number)
            | Location::VectorRegister(number) => number,
            Location::IntSpill(_) => 30,
            Location::FloatSpill(_) => 5,
        };
        match selected.operation {
            Operation::Enter | Operation::Leave => {
                let entering = selected.operation == Operation::Enter;
                let size = self.frame.size_bytes as i64;
                if entering {
                    self.adjust(SP, SP, -size);
                }
                for index in 0..self.frame.saved_int_registers.len() {
                    let (number, offset) = self.frame.saved_int_registers[index];
                    self.stack_int(!entering, number, SP, offset as i64);
                }
                for index in 0..self.frame.saved_float_registers.len() {
                    let (number, offset) = self.frame.saved_float_registers[index];
                    self.stack_float(!entering, number, SP, offset as i64);
                }
                self.adjust(if entering { FP } else { SP }, SP, size);
            }
            Operation::LoadLocal(index) => self.stack_int(
                true,
                destination,
                FP,
                self.relative(self.frame.local_offsets[index]),
            ),
            Operation::StoreLocal(index) => self.stack_int(
                false,
                right,
                FP,
                self.relative(self.frame.local_offsets[index]),
            ),
            Operation::LoadFloatLocal(index) => self.stack_float(
                true,
                destination,
                FP,
                self.relative(self.frame.local_offsets[index]),
            ),
            Operation::StoreFloatLocal(index) => self.stack_float(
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
                self.emit(operation, destination, base, right, ZERO);
            }
            Operation::FloatLoad(precision, offset) | Operation::FloatStore(precision, offset) => {
                let (base, offset) = self.address(left, offset);
                let operation = if matches!(selected.operation, Operation::FloatLoad(..)) {
                    Operation::FloatLoad(precision, offset)
                } else {
                    Operation::FloatStore(precision, offset)
                };
                self.emit(operation, destination, base, right, ZERO);
            }
            other @ Operation::Label(_)
            | other @ Operation::Return
            | other @ Operation::Constant(_)
            | other @ Operation::XorImmediate(_)
            | other @ Operation::AndImmediate(_)
            | other @ Operation::ShiftLeft(_)
            | other @ Operation::ShiftRight(..)
            | other @ Operation::Binary(_)
            | other @ Operation::FloatBinary(..)
            | other @ Operation::FloatSqrt(..)
            | other @ Operation::FloatFma(..)
            | other @ Operation::FloatCompare(..)
            | other @ Operation::FloatClassify(_)
            | other @ Operation::FloatConvert(..)
            | other @ Operation::FloatMove(_)
            | other @ Operation::VectorSetLength(..)
            | other @ Operation::VectorLoad(_)
            | other @ Operation::VectorStore(_)
            | other @ Operation::VectorBroadcastInt
            | other @ Operation::VectorBroadcastFloat
            | other @ Operation::VectorMoveFromScalar
            | other @ Operation::VectorMoveToScalar
            | other @ Operation::VectorBinary(_)
            | other @ Operation::AddressData(_)
            | other @ Operation::Jump(_)
            | other @ Operation::Call(_)
            | other @ Operation::Branch(..)
            | other @ Operation::Ecall
            | other @ Operation::Trap => self.emit(other, destination, left, right, third),
        }
        match home {
            Location::IntSpill(index) => {
                self.stack_int(
                    false,
                    destination,
                    FP,
                    self.relative(self.frame.spill_offsets[index]),
                );
            }
            Location::FloatSpill(index) => {
                self.stack_float(
                    false,
                    destination,
                    FP,
                    self.relative(self.frame.spill_offsets[index]),
                );
            }
            Location::IntRegister(_) | Location::FloatRegister(_) | Location::VectorRegister(_) => {
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collect_register_mask_returns_sorted_unique_registers() {
        assert!(collect_register_mask(0).is_empty());
        let mask = (1u32 << 27) | (1u32 << 9) | (1u32 << 18) | (1u32 << 9);
        assert_eq!(collect_register_mask(mask), vec![9, 18, 27]);
    }

    #[test]
    fn binder_elides_noop_moves_and_expands_large_offsets() {
        let mut code = Vec::new();
        let frame = allocation::plan_riscv64_frame_extended(&[], 0, &[], &[]).unwrap();
        let mut binder = Binder {
            code: &mut code,
            frame,
            homes: Vec::new(),
        };
        binder.emit(Operation::AddImmediate(0), 10, 10, ZERO, ZERO);
        binder.emit(
            Operation::FloatBinary(
                FloatPrecision::Double,
                FloatBinaryOp::SignInject,
                RoundingMode::NearestEven,
            ),
            10,
            10,
            10,
            ZERO,
        );
        assert!(binder.code.is_empty());

        assert_eq!(binder.address(FP, -16), (FP, -16));
        assert_eq!(binder.address(FP, 4096), (31, 0));
        assert_eq!(binder.code.len(), 2);
        assert_eq!(binder.code[0].operation, Operation::Constant(4096));
        assert_eq!(binder.code[0].destination, 31);
        assert_eq!(binder.code[1].operation, Operation::Binary(Alu::Add));
        assert_eq!(binder.code[1].destination, 31);
        assert_eq!(binder.code[1].left, FP);
        assert_eq!(binder.code[1].right, 31);
    }
}
