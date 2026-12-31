// Lowers LP64D function parameters, calls, returns, and Linux `ecall`
// syscalls for RV64GC (floats/HFAs in `fa0..fa7`, integers and `<= 16`-byte
// aggregates in `a0..a7` + stack, `> 16`-byte aggregates indirectly with
// `sret` in `a0`).

use super::*;
use calling_conventions::{
    IndirectPointerLocation, MachineRegister, RISCV_ARGUMENT_REGISTERS,
    RISCV_FLOAT_ARGUMENT_REGISTERS, ValueLocation, ValuePlacement,
};
use legalized_operations::{
    LegalizedNormalizedForeignCall, LegalizedScalarArgument, LegalizedScalarCall,
    LegalizedScalarParameter, LegalizedValueDefinition,
};
use semantic_vocabulary::IeeeFloatFormat;
use target_vocabulary::{AbstractCallTarget, LegalizedCallUnitParameter};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ScalarLocation {
    IntRegister(u8),
    FloatRegister(u8),
    Stack(i64),
}

const fn align_up_16(bytes: i64) -> i64 {
    (bytes + 15) & !15
}

const fn float_precision_for_bytes(byte_size: u32) -> FloatPrecision {
    if byte_size == 4 {
        FloatPrecision::Single
    } else {
        FloatPrecision::Double
    }
}

const fn float_move_from_int(format: IeeeFloatFormat) -> FloatMoveOp {
    match format {
        IeeeFloatFormat::Binary32 => FloatMoveOp::SingleFromInt,
        IeeeFloatFormat::Binary64 => FloatMoveOp::DoubleFromInt,
    }
}

const fn float_move_to_int(format: IeeeFloatFormat) -> FloatMoveOp {
    match format {
        IeeeFloatFormat::Binary32 => FloatMoveOp::IntFromSingle,
        IeeeFloatFormat::Binary64 => FloatMoveOp::IntFromDouble,
    }
}

const fn syscall_expected_arguments(number: i64) -> Option<usize> {
    match number {
        64 => Some(3),
        93 | 94 => Some(1),
        _ => None,
    }
}

fn outgoing_stack_end(location: &ValueLocation) -> i64 {
    match *location {
        ValueLocation::Stack {
            stack_byte_offset,
            byte_size,
            ..
        } => i64::from(stack_byte_offset) + i64::from(byte_size.max(8)),
        ValueLocation::Indirect {
            pointer,
            copy_stack_byte_offset,
            byte_size,
            ..
        } => {
            let mut end = 0i64;
            if let IndirectPointerLocation::Stack {
                stack_byte_offset, ..
            } = pointer
            {
                end = end.max(i64::from(stack_byte_offset) + 8);
            }
            if let Some(copy_offset) = copy_stack_byte_offset {
                end = end.max(i64::from(copy_offset) + i64::from(byte_size));
            }
            end
        }
        ValueLocation::Register { .. } => 0,
    }
}

fn scalar_location(placement: &ValuePlacement) -> Result<ScalarLocation, String> {
    match placement.locations.as_slice() {
        [
            ValueLocation::Register {
                register: MachineRegister::RiscvX(number),
                value_byte_offset: 0,
                ..
            },
        ] if RISCV_ARGUMENT_REGISTERS.contains(number) => Ok(ScalarLocation::IntRegister(*number)),
        [
            ValueLocation::Register {
                register: MachineRegister::RiscvF(number),
                value_byte_offset: 0,
                ..
            },
        ] if RISCV_FLOAT_ARGUMENT_REGISTERS.contains(number) => {
            Ok(ScalarLocation::FloatRegister(*number))
        }
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                ..
            },
        ] if stack_byte_offset.is_multiple_of(8) => {
            Ok(ScalarLocation::Stack(i64::from(*stack_byte_offset)))
        }
        _ => Err("unsupported linux_riscv64 scalar ABI placement".into()),
    }
}

impl Selector<'_> {
    pub(super) fn parameter(&mut self, parameter: &LegalizedScalarParameter) -> Result<(), String> {
        match parameter.scalar_type {
            ClosedScalarType::IeeeFloat(format) => {
                let prec = float::precision(format);
                match scalar_location(&parameter.placement)? {
                    ScalarLocation::FloatRegister(number) => {
                        self.float_copy(Value(parameter.value), FixedFloat(number));
                    }
                    ScalarLocation::IntRegister(number) => {
                        self.unary(
                            Operation::FloatMove(float_move_from_int(format)),
                            Value(parameter.value),
                            Fixed(number),
                        );
                    }
                    ScalarLocation::Stack(offset) => {
                        self.unary(
                            Operation::FloatLoad(prec, offset),
                            Value(parameter.value),
                            Fixed(FP),
                        );
                    }
                }
            }
            ClosedScalarType::UnsizedBoolean
            | ClosedScalarType::BooleanBits(_)
            | ClosedScalarType::Integer(_)
            | ClosedScalarType::Callable(_) => {
                let register = match scalar_location(&parameter.placement)? {
                    ScalarLocation::IntRegister(number) => Fixed(number),
                    ScalarLocation::Stack(offset) => {
                        self.unary(Operation::Load(Access::Double, offset), TEMP, Fixed(FP));
                        TEMP
                    }
                    ScalarLocation::FloatRegister(_) => {
                        return Err("integer parameter placed in float register".into());
                    }
                };
                self.normalize(Value(parameter.value), register, parameter.scalar_type);
            }
        }
        Ok(())
    }

    pub(super) fn structural_parameter(
        &mut self,
        parameter: &LegalizedCallUnitParameter,
    ) -> Result<(), String> {
        let place = parameter.semantic.place;
        let placement = &parameter.target.placement;
        let slot = self.local_slot(place)?;
        match placement.locations.as_slice() {
            [] => {}
            [ValueLocation::Indirect { pointer, .. }] => match *pointer {
                IndirectPointerLocation::Register(MachineRegister::RiscvX(number)) => {
                    self.emit(
                        Operation::StoreLocal(slot.slot_index),
                        NONE,
                        NONE,
                        Fixed(number),
                    );
                }
                IndirectPointerLocation::Stack {
                    stack_byte_offset, ..
                } => {
                    self.unary(
                        Operation::Load(Access::Double, i64::from(stack_byte_offset)),
                        TEMP,
                        Fixed(FP),
                    );
                    self.emit(Operation::StoreLocal(slot.slot_index), NONE, NONE, TEMP);
                }
                _ => return Err("unsupported RISC-V indirect parameter pointer".into()),
            },
            locations => {
                self.unary(Operation::AddressLocal(slot.slot_index), SECOND, NONE);
                for location in locations {
                    match *location {
                        ValueLocation::Register {
                            register: MachineRegister::RiscvX(number),
                            value_byte_offset,
                            byte_size,
                        } => {
                            self.store_chunk_from_int(
                                SECOND,
                                i64::from(value_byte_offset),
                                Fixed(number),
                                byte_size,
                            );
                        }
                        ValueLocation::Register {
                            register: MachineRegister::RiscvF(number),
                            value_byte_offset,
                            byte_size,
                        } => {
                            let prec = float_precision_for_bytes(byte_size);
                            self.emit(
                                Operation::FloatStore(prec, i64::from(value_byte_offset)),
                                NONE,
                                SECOND,
                                FixedFloat(number),
                            );
                        }
                        ValueLocation::Stack {
                            stack_byte_offset,
                            value_byte_offset,
                            byte_size,
                            ..
                        } => {
                            self.unary(
                                Operation::Load(Access::Double, i64::from(stack_byte_offset)),
                                TEMP,
                                Fixed(FP),
                            );
                            self.store_chunk_from_int(
                                SECOND,
                                i64::from(value_byte_offset),
                                TEMP,
                                byte_size,
                            );
                        }
                        ValueLocation::Register { .. } | ValueLocation::Indirect { .. } => {
                            return Err("unsupported RISC-V structural parameter location".into());
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn store_chunk_from_int(
        &mut self,
        base: Register,
        offset: i64,
        source: Register,
        byte_size: u32,
    ) {
        match byte_size {
            0 => {}
            8 => self.emit(Operation::Store(Access::Double, offset), NONE, base, source),
            4 => self.emit(Operation::Store(Access::Word, offset), NONE, base, source),
            2 => self.emit(Operation::Store(Access::Half, offset), NONE, base, source),
            1 => self.emit(Operation::Store(Access::Byte, offset), NONE, base, source),
            n => {
                // Arbitrary 3/5/6/7-byte trailing fragment: store byte-by-byte.
                self.copy(THIRD, source);
                for byte_index in 0..n {
                    self.emit(
                        Operation::Store(Access::Byte, offset + i64::from(byte_index)),
                        NONE,
                        base,
                        THIRD,
                    );
                    if byte_index + 1 < n {
                        self.unary(Operation::ShiftRight(8, false), THIRD, THIRD);
                    }
                }
            }
        }
    }

    fn load_chunk_to_int(
        &mut self,
        destination: Register,
        base: Register,
        offset: i64,
        byte_size: u32,
    ) {
        match byte_size {
            0 => {}
            8 => self.unary(Operation::Load(Access::Double, offset), destination, base),
            4 => self.unary(Operation::Load(Access::Word, offset), destination, base),
            2 => self.unary(Operation::Load(Access::Half, offset), destination, base),
            1 => self.unary(Operation::Load(Access::Byte, offset), destination, base),
            n if destination != base => {
                // Seed `destination` directly with the most-significant byte,
                // eliminating the initial `li dst, 0` and first `or`.
                self.unary(
                    Operation::Load(Access::Byte, offset + i64::from(n - 1)),
                    destination,
                    base,
                );
                for byte_index in (0..n - 1).rev() {
                    self.unary(Operation::ShiftLeft(8), destination, destination);
                    self.unary(
                        Operation::Load(Access::Byte, offset + i64::from(byte_index)),
                        THIRD,
                        base,
                    );
                    self.emit(Operation::Binary(Alu::Or), destination, destination, THIRD);
                }
            }
            n => {
                self.constant(destination, 0);
                for byte_index in (0..n).rev() {
                    if byte_index + 1 < n {
                        self.unary(Operation::ShiftLeft(8), destination, destination);
                    }
                    self.unary(
                        Operation::Load(Access::Byte, offset + i64::from(byte_index)),
                        THIRD,
                        base,
                    );
                    self.emit(Operation::Binary(Alu::Or), destination, destination, THIRD);
                }
            }
        }
    }

    pub(super) fn outgoing_scalar(
        &mut self,
        destination: Register,
        source: Register,
        value_type: ClosedScalarType,
    ) {
        // RV64 LP64D requires 32-bit unsigned scalars passed or returned in
        // 64-bit integer registers to be sign-extended from bit 31.
        if matches!(value_type, ClosedScalarType::Integer(integer) if integer.bits() == 32 && integer.sign() == IntegerSign::Unsigned)
        {
            self.unary(Operation::ShiftLeft(32), TEMP, source);
            self.unary(Operation::ShiftRight(32, true), destination, TEMP);
        } else {
            self.copy(destination, source);
        }
    }

    pub(super) fn return_value(
        &mut self,
        returned: &Returned,
        result_placement: Option<&ValuePlacement>,
    ) -> Result<(), String> {
        match returned {
            Returned::Unit => self.constant(Fixed(A0), 0),
            Returned::Value { value, scalar_type } => match scalar_type {
                ClosedScalarType::IeeeFloat(_) => {
                    self.float_copy(FixedFloat(FA0), Value(*value));
                }
                ClosedScalarType::UnsizedBoolean
                | ClosedScalarType::BooleanBits(_)
                | ClosedScalarType::Integer(_)
                | ClosedScalarType::Callable(_) => {
                    self.outgoing_scalar(Fixed(A0), Value(*value), *scalar_type);
                }
            },
            Returned::SharedDescriptor { place } | Returned::StructuralParameter { place } => {
                self.return_structural_place(*place, result_placement)?;
            }
            Returned::Structural { source } => {
                self.return_structural_place(source.place(), result_placement)?;
            }
        }
        Ok(())
    }

    fn return_structural_place(
        &mut self,
        place: PlaceId,
        result_placement: Option<&ValuePlacement>,
    ) -> Result<(), String> {
        let Some(placement) = result_placement else {
            self.constant(Fixed(A0), 0);
            return Ok(());
        };
        match placement.locations.as_slice() {
            [] => {
                self.constant(Fixed(A0), 0);
            }
            [ValueLocation::Indirect { byte_size, .. }] => {
                let sret = self
                    .sret_slot
                    .ok_or("missing RISC-V indirect return slot")?;
                self.address_of_place(place, SECOND)?;
                // Load `sret` directly into `a0`: `copy_bytes` never modifies `dst`
                // (it uses `THIRD` for inline copies and `AUX`/`AUX2` for bulk loops),
                // so `a0` already holds the LP64D indirect return pointer afterwards.
                self.unary(Operation::LoadLocal(sret), Fixed(A0), NONE);
                self.copy_bytes(Fixed(A0), SECOND, *byte_size);
            }
            locations => {
                self.address_of_place(place, SECOND)?;
                for location in locations {
                    match *location {
                        ValueLocation::Register {
                            register: MachineRegister::RiscvX(number),
                            value_byte_offset,
                            byte_size,
                        } => {
                            self.load_chunk_to_int(
                                Fixed(number),
                                SECOND,
                                i64::from(value_byte_offset),
                                byte_size,
                            );
                        }
                        ValueLocation::Register {
                            register: MachineRegister::RiscvF(number),
                            value_byte_offset,
                            byte_size,
                        } => {
                            let prec = float_precision_for_bytes(byte_size);
                            self.unary(
                                Operation::FloatLoad(prec, i64::from(value_byte_offset)),
                                FixedFloat(number),
                                SECOND,
                            );
                        }
                        ValueLocation::Register { .. }
                        | ValueLocation::Stack { .. }
                        | ValueLocation::Indirect { .. } => {
                            return Err("unsupported RISC-V structural return placement".into());
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn call(
        &mut self,
        call: &LegalizedScalarCall,
        result: Option<LegalizedValueDefinition>,
    ) -> Result<(), String> {
        let AbstractCallTarget::Machine(callee) = call.target else {
            return Err("linux_riscv64 requires a direct callee".into());
        };
        if call
            .stored_plan_placements(CallingPolicy::RiscvLp64d)
            .is_none()
            || call.suspension_crossing.is_some()
            || !call.claim_transfers.is_empty()
            || !call.access_bindings.is_empty()
            || call
                .crash_continuations
                .iter()
                .any(|route| route.cause != terminal_psi::CrashCause::Trap)
            || !call.call_plan.callback_materializations.is_empty()
        {
            return Err("unsupported linux_riscv64 call contract".into());
        }

        // Compute total outgoing stack area needed (stack args + indirect copy slots).
        let mut max_end = 0i64;
        for argument in call.arguments.iter() {
            for location in &argument.placement().locations {
                max_end = max_end.max(outgoing_stack_end(location));
            }
        }
        let stack_bytes = align_up_16(max_end);
        if stack_bytes > 0 {
            self.unary(Operation::AddImmediate(-stack_bytes), Fixed(SP), Fixed(SP));
        }

        // Pass indirect return buffer pointer in a0 if callee returns >16B aggregate.
        if let Some(structural_result) = &call.structural_result
            && let Some(placement) = &call.result_placement
            && matches!(
                placement.locations.as_slice(),
                [ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(MachineRegister::RiscvX(10)),
                    ..
                }]
            )
        {
            let slot = self.local(structural_result.place)?;
            self.unary(Operation::AddressLocal(slot), Fixed(A0), NONE);
        }

        // Marshal all arguments into their LP64D registers and outgoing stack slots.
        for argument in call.arguments.iter() {
            match argument {
                LegalizedScalarArgument::Scalar {
                    source,
                    placement: assigned,
                } => {
                    let scalar_type = ClosedScalarType::try_from(source.scalar_type)
                        .map_err(|_| "open RISC-V argument type")?;
                    match scalar_type {
                        ClosedScalarType::IeeeFloat(format) => {
                            let prec = float::precision(format);
                            match scalar_location(assigned)? {
                                ScalarLocation::FloatRegister(number) => {
                                    self.float_copy(FixedFloat(number), Value(source.value));
                                }
                                ScalarLocation::IntRegister(number) => {
                                    self.unary(
                                        Operation::FloatMove(float_move_to_int(format)),
                                        Fixed(number),
                                        Value(source.value),
                                    );
                                }
                                ScalarLocation::Stack(offset) => {
                                    self.emit(
                                        Operation::FloatStore(prec, offset),
                                        NONE,
                                        Fixed(SP),
                                        Value(source.value),
                                    );
                                }
                            }
                        }
                        ClosedScalarType::UnsizedBoolean
                        | ClosedScalarType::BooleanBits(_)
                        | ClosedScalarType::Integer(_)
                        | ClosedScalarType::Callable(_) => match scalar_location(assigned)? {
                            ScalarLocation::IntRegister(number) => {
                                self.outgoing_scalar(
                                    Fixed(number),
                                    Value(source.value),
                                    scalar_type,
                                );
                            }
                            ScalarLocation::Stack(offset) => {
                                let stored = if matches!(scalar_type, ClosedScalarType::Integer(integer) if integer.bits() == 32 && integer.sign() == IntegerSign::Unsigned)
                                {
                                    self.outgoing_scalar(TEMP, Value(source.value), scalar_type);
                                    TEMP
                                } else {
                                    Value(source.value)
                                };
                                self.emit(
                                    Operation::Store(Access::Double, offset),
                                    NONE,
                                    Fixed(SP),
                                    stored,
                                );
                            }
                            ScalarLocation::FloatRegister(_) => {
                                return Err("integer argument placed in float register".into());
                            }
                        },
                    }
                }
                LegalizedScalarArgument::Structural {
                    semantic,
                    target,
                    indices,
                } => {
                    self.marshal_structural_argument(
                        semantic.place,
                        &semantic.path,
                        indices,
                        &target.destination,
                    )?;
                }
            }
        }

        self.simple(Operation::Call(callee));
        if stack_bytes > 0 {
            self.unary(Operation::AddImmediate(stack_bytes), Fixed(SP), Fixed(SP));
        }

        // Receive scalar or structural result.
        if let Some(result) = result {
            let placement = call
                .result_placement
                .as_ref()
                .ok_or("missing LP64D result")?;
            match result.scalar_type {
                ClosedScalarType::IeeeFloat(_) => {
                    if !matches!(
                        scalar_location(placement)?,
                        ScalarLocation::FloatRegister(FA0)
                    ) {
                        return Err("invalid linux_riscv64 float result placement".into());
                    }
                    self.float_copy(Value(result.value), FixedFloat(FA0));
                }
                ClosedScalarType::UnsizedBoolean
                | ClosedScalarType::BooleanBits(_)
                | ClosedScalarType::Integer(_)
                | ClosedScalarType::Callable(_) => {
                    if !matches!(scalar_location(placement)?, ScalarLocation::IntRegister(A0)) {
                        return Err("invalid linux_riscv64 scalar result placement".into());
                    }
                    self.normalize(Value(result.value), Fixed(A0), result.scalar_type);
                }
            }
        } else if let Some(structural_result) = &call.structural_result
            && let Some(placement) = &call.result_placement
        {
            match placement.locations.as_slice() {
                [] | [ValueLocation::Indirect { .. }] => {
                    // Indirect sret callee already wrote directly into structural_result.place.
                }
                locations => {
                    let slot = self.local(structural_result.place)?;
                    self.unary(Operation::AddressLocal(slot), SECOND, NONE);
                    for location in locations {
                        match *location {
                            ValueLocation::Register {
                                register: MachineRegister::RiscvX(number),
                                value_byte_offset,
                                byte_size,
                            } => {
                                self.store_chunk_from_int(
                                    SECOND,
                                    i64::from(value_byte_offset),
                                    Fixed(number),
                                    byte_size,
                                );
                            }
                            ValueLocation::Register {
                                register: MachineRegister::RiscvF(number),
                                value_byte_offset,
                                byte_size,
                            } => {
                                let prec = float_precision_for_bytes(byte_size);
                                self.emit(
                                    Operation::FloatStore(prec, i64::from(value_byte_offset)),
                                    NONE,
                                    SECOND,
                                    FixedFloat(number),
                                );
                            }
                            ValueLocation::Register { .. }
                            | ValueLocation::Stack { .. }
                            | ValueLocation::Indirect { .. } => {
                                return Err("unsupported RISC-V structural call result".into());
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn marshal_structural_argument(
        &mut self,
        place: PlaceId,
        path: &[terminal_psi::StructuralPathSegment],
        indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
        placement: &ValuePlacement,
    ) -> Result<(), String> {
        match placement.locations.as_slice() {
            [] => {}
            [
                ValueLocation::Indirect {
                    pointer,
                    copy_stack_byte_offset,
                    byte_size,
                    ..
                },
            ] => {
                // Compute source address into SECOND.
                self.address_of_path(place, path, indices, SECOND)?;
                if let Some(copy_offset) = *copy_stack_byte_offset {
                    let copy_offset = i64::from(copy_offset);
                    let inline_copy = *byte_size <= 64;
                    match pointer {
                        IndirectPointerLocation::Register(MachineRegister::RiscvX(number)) => {
                            let target_register = Fixed(*number);
                            if inline_copy {
                                // Inline `copy_bytes` preserves `dst`, so compute `SP + copy_offset`
                                // directly into the argument register once.
                                if copy_offset == 0 {
                                    self.copy(target_register, Fixed(SP));
                                } else {
                                    self.unary(
                                        Operation::AddImmediate(copy_offset),
                                        target_register,
                                        Fixed(SP),
                                    );
                                }
                                self.copy_bytes(target_register, SECOND, *byte_size);
                            } else {
                                let copy_dst = if copy_offset == 0 {
                                    Fixed(SP)
                                } else {
                                    self.unary(
                                        Operation::AddImmediate(copy_offset),
                                        TEMP,
                                        Fixed(SP),
                                    );
                                    TEMP
                                };
                                self.copy_bytes(copy_dst, SECOND, *byte_size);
                                if copy_offset == 0 {
                                    self.copy(target_register, Fixed(SP));
                                } else {
                                    self.unary(
                                        Operation::AddImmediate(copy_offset),
                                        target_register,
                                        Fixed(SP),
                                    );
                                }
                            }
                        }
                        IndirectPointerLocation::Stack {
                            stack_byte_offset, ..
                        } => {
                            let copy_dst = if copy_offset == 0 {
                                Fixed(SP)
                            } else {
                                self.unary(Operation::AddImmediate(copy_offset), TEMP, Fixed(SP));
                                TEMP
                            };
                            self.copy_bytes(copy_dst, SECOND, *byte_size);
                            let pointer_register = if copy_offset == 0 {
                                Fixed(SP)
                            } else {
                                if !inline_copy {
                                    self.unary(
                                        Operation::AddImmediate(copy_offset),
                                        TEMP,
                                        Fixed(SP),
                                    );
                                }
                                TEMP
                            };
                            self.emit(
                                Operation::Store(Access::Double, i64::from(*stack_byte_offset)),
                                NONE,
                                Fixed(SP),
                                pointer_register,
                            );
                        }
                        _ => return Err("unsupported RISC-V indirect argument pointer".into()),
                    }
                } else {
                    match pointer {
                        IndirectPointerLocation::Register(MachineRegister::RiscvX(number)) => {
                            self.copy(Fixed(*number), SECOND);
                        }
                        IndirectPointerLocation::Stack {
                            stack_byte_offset, ..
                        } => {
                            self.emit(
                                Operation::Store(Access::Double, i64::from(*stack_byte_offset)),
                                NONE,
                                Fixed(SP),
                                SECOND,
                            );
                        }
                        _ => return Err("unsupported RISC-V indirect argument pointer".into()),
                    }
                }
            }
            locations => {
                self.address_of_path(place, path, indices, SECOND)?;
                for location in locations {
                    match *location {
                        ValueLocation::Register {
                            register: MachineRegister::RiscvX(number),
                            value_byte_offset,
                            byte_size,
                        } => {
                            self.load_chunk_to_int(
                                Fixed(number),
                                SECOND,
                                i64::from(value_byte_offset),
                                byte_size,
                            );
                        }
                        ValueLocation::Register {
                            register: MachineRegister::RiscvF(number),
                            value_byte_offset,
                            byte_size,
                        } => {
                            let prec = float_precision_for_bytes(byte_size);
                            self.unary(
                                Operation::FloatLoad(prec, i64::from(value_byte_offset)),
                                FixedFloat(number),
                                SECOND,
                            );
                        }
                        ValueLocation::Stack {
                            stack_byte_offset,
                            value_byte_offset,
                            byte_size,
                            ..
                        } => {
                            self.load_chunk_to_int(
                                TEMP,
                                SECOND,
                                i64::from(value_byte_offset),
                                byte_size,
                            );
                            self.emit(
                                Operation::Store(Access::Double, i64::from(stack_byte_offset)),
                                NONE,
                                Fixed(SP),
                                TEMP,
                            );
                        }
                        ValueLocation::Register { .. } | ValueLocation::Indirect { .. } => {
                            return Err("unsupported RISC-V structural argument location".into());
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn syscall(
        &mut self,
        call: &LegalizedNormalizedForeignCall,
        result: Option<LegalizedValueDefinition>,
    ) -> Result<(), String> {
        let binding = call
            .binding
            .system_call()
            .ok_or("linux_riscv64 requires a Linux syscall binding")?;
        let Some(expected) = syscall_expected_arguments(binding.number) else {
            return Err("unsupported linux_riscv64 syscall binding".into());
        };
        if binding.target != target::TargetProfile::LinuxRiscv64
            || !call.binding.matches_execution(call.provider_execution)
            || !call.binding.has_valid_entry_mechanism()
            || !call.callbacks.is_empty()
            || call.suspension_crossing.is_some()
        {
            return Err("unsupported linux_riscv64 syscall binding".into());
        }
        if call.scalar_arguments.len() + call.structural_arguments.len() != expected {
            return Err("incomplete linux_riscv64 syscall arguments".into());
        }
        let mut assigned = 0u8;
        for argument in call.scalar_arguments.iter() {
            let ScalarLocation::IntRegister(number) = scalar_location(&argument.placement)? else {
                return Err("stack argument to ecall".into());
            };
            if argument.parameter_index != u32::from(number - A0)
                || (binding.number == 64 && number == A0 + 1)
            {
                return Err("linux_riscv64 write requires a borrowed buffer".into());
            }
            self.copy(Fixed(number), Value(argument.source_value()));
            assigned |= 1 << (number - A0);
        }
        for (argument_index, argument) in call.structural_arguments.iter().enumerate() {
            if binding.number != 64
                || !matches!(
                    argument.access,
                    terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow
                )
            {
                return Err(
                    "linux_riscv64 syscall structural argument must be a write borrow".into(),
                );
            }
            let argument_indices = call
                .structural_indices
                .get(argument_index)
                .map(AsRef::as_ref)
                .unwrap_or(&[]);
            let slot = self.local_slot(argument.place)?;
            let is_view = self.is_view_or_byte_sequence_place(slot);
            if is_view && argument.path.is_empty() && argument_indices.is_empty() {
                // ByteView / ByteSequence literal / ElementView: descriptor is (ptr @ +0, len @ +8).
                self.address_of_place(argument.place, TEMP)?;
                self.unary(Operation::Load(Access::Double, 0), Fixed(A0 + 1), TEMP);
                self.unary(Operation::Load(Access::Double, 8), TEMP, TEMP);
                let in_bounds = self.label();
                self.emit(
                    Operation::Branch(Condition::GreaterEqualUnsigned, in_bounds),
                    NONE,
                    TEMP,
                    Fixed(A0 + 2),
                );
                self.simple(Operation::Trap);
                self.simple(Operation::Label(in_bounds));
                assigned |= 2;
            } else {
                self.address_of_path(
                    argument.place,
                    &argument.path,
                    argument_indices,
                    Fixed(A0 + 1),
                )?;
                if argument.source_byte_offset != 0 {
                    self.unary(
                        Operation::AddImmediate(i64::from(argument.source_byte_offset)),
                        Fixed(A0 + 1),
                        Fixed(A0 + 1),
                    );
                }
                let extent = i64::from(slot.byte_size.saturating_sub(argument.source_byte_offset));
                let in_bounds = self.label();
                self.constant(TEMP, extent);
                self.emit(
                    Operation::Branch(Condition::GreaterEqualUnsigned, in_bounds),
                    NONE,
                    TEMP,
                    Fixed(A0 + 2),
                );
                self.simple(Operation::Trap);
                self.simple(Operation::Label(in_bounds));
                assigned |= 2;
            }
        }
        if assigned != (1 << expected) - 1 {
            return Err("incomplete linux_riscv64 syscall arguments".into());
        }
        self.constant(Fixed(A7), binding.number);
        self.simple(Operation::Ecall);
        if binding.number != 64 {
            self.simple(Operation::Trap);
        }
        if let Some(result) = result {
            self.normalize(Value(result.value), Fixed(A0), result.scalar_type);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::{ValueLocation, ValueShape};

    #[test]
    fn lp64d_call_selection_helpers_match_abi() {
        let int_register = ValuePlacement {
            shape: ValueShape::integer(8, 8),
            locations: vec![ValueLocation::Register {
                register: MachineRegister::RiscvX(A0 + 3),
                value_byte_offset: 0,
                byte_size: 8,
            }],
        };
        assert_eq!(
            scalar_location(&int_register),
            Ok(ScalarLocation::IntRegister(13))
        );

        let float_register = ValuePlacement {
            shape: ValueShape::float(8),
            locations: vec![ValueLocation::Register {
                register: MachineRegister::RiscvF(FA0 + 7),
                value_byte_offset: 0,
                byte_size: 8,
            }],
        };
        assert_eq!(
            scalar_location(&float_register),
            Ok(ScalarLocation::FloatRegister(17))
        );

        let stack_argument = ValuePlacement {
            shape: ValueShape::integer(8, 8),
            locations: vec![ValueLocation::Stack {
                stack_byte_offset: 16,
                value_byte_offset: 0,
                byte_size: 8,
                alignment: 8,
            }],
        };
        assert_eq!(
            scalar_location(&stack_argument),
            Ok(ScalarLocation::Stack(16))
        );

        let unaligned_stack = ValuePlacement {
            shape: ValueShape::integer(4, 4),
            locations: vec![ValueLocation::Stack {
                stack_byte_offset: 12,
                value_byte_offset: 0,
                byte_size: 4,
                alignment: 4,
            }],
        };
        assert!(scalar_location(&unaligned_stack).is_err());

        assert_eq!(align_up_16(0), 0);
        assert_eq!(align_up_16(1), 16);
        assert_eq!(align_up_16(16), 16);
        assert_eq!(align_up_16(24), 32);

        assert_eq!(outgoing_stack_end(&stack_argument.locations[0]), 24);
        assert_eq!(
            outgoing_stack_end(&ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Stack {
                    stack_byte_offset: 8,
                    alignment: 8,
                },
                copy_stack_byte_offset: Some(24),
                byte_size: 20,
                alignment: 8,
            }),
            44
        );
        assert_eq!(float_precision_for_bytes(4), FloatPrecision::Single);
        assert_eq!(float_precision_for_bytes(8), FloatPrecision::Double);
        assert_eq!(
            float_move_from_int(IeeeFloatFormat::Binary32),
            FloatMoveOp::SingleFromInt
        );
        assert_eq!(
            float_move_to_int(IeeeFloatFormat::Binary64),
            FloatMoveOp::IntFromDouble
        );
        assert_eq!(syscall_expected_arguments(64), Some(3));
        assert_eq!(syscall_expected_arguments(93), Some(1));
        assert_eq!(syscall_expected_arguments(94), Some(1));
        assert_eq!(syscall_expected_arguments(63), None);
    }

    #[test]
    fn optimized_chunk_loads_sret_and_indirect_arg_marshaling_work() {
        let machine = MachineId::new(1).unwrap();
        let place = PlaceId::new(1).unwrap();
        let mut data = Vec::new();
        let mut selector = Selector {
            machine,
            code: Vec::new(),
            locals: vec![LocalSlot {
                place,
                slot_index: 0,
                byte_size: 24,
                alignment: 8,
                kind: PlaceKind::Owned,
                structural_type: None,
            }],
            local_layouts: vec![(24, 8), (8, 8)],
            sret_slot: Some(1),
            parallel_scalar_slots: Vec::new(),
            parallel_structural_slots: Vec::new(),
            float_values: Vec::new(),
            value_types: Vec::new(),
            resolver: None,
            layouts: None,
            data: &mut data,
            label_count: 0,
        };

        // 1. 0-byte chunk ops emit nothing; 3-byte chunk load emits 7 ops (no `li 0` or first `or`).
        selector.store_chunk_from_int(SECOND, 0, Fixed(A0), 0);
        selector.load_chunk_to_int(Fixed(A0), SECOND, 0, 0);
        assert!(selector.code.is_empty());

        selector.load_chunk_to_int(Fixed(A0), SECOND, 8, 3);
        assert_eq!(selector.code.len(), 7);
        assert_eq!(
            selector.code[0].operation,
            Operation::Load(Access::Byte, 10)
        );
        assert_eq!(selector.code[0].destination, Fixed(A0));
        assert_eq!(selector.code[1].operation, Operation::ShiftLeft(8));

        // Simulate 3/5/6/7-byte store + load roundtrip against a byte buffer.
        for (size, expected) in [
            (3u32, 0x00ab_cd12u64),
            (5u32, 0x0000_0055_4433_2211u64),
            (6u32, 0x0000_f6e5_d4c3_b2a1u64),
            (7u32, 0x0077_6655_4433_2211u64),
        ] {
            selector.code.clear();
            selector.store_chunk_from_int(SECOND, 4, Fixed(A0), size);
            let mut memory = [0u8; 16];
            let mut registers = [0u64; 32];
            registers[A0 as usize] = expected;
            for instruction in &selector.code {
                match instruction.operation {
                    Operation::AddImmediate(0) => {
                        if let (Fixed(destination), Fixed(left)) =
                            (instruction.destination, instruction.left)
                        {
                            registers[destination as usize] = registers[left as usize];
                        }
                    }
                    Operation::Store(Access::Byte, offset) => {
                        if let Fixed(right) = instruction.right {
                            memory[offset as usize] = registers[right as usize] as u8;
                        }
                    }
                    Operation::ShiftRight(sh, false) => {
                        if let (Fixed(destination), Fixed(left)) =
                            (instruction.destination, instruction.left)
                        {
                            registers[destination as usize] = registers[left as usize] >> sh;
                        }
                    }
                    other @ Operation::Label(_)
                    | other @ Operation::Enter
                    | other @ Operation::Leave
                    | other @ Operation::Return
                    | other @ Operation::Constant(_)
                    | other @ Operation::AddImmediate(_)
                    | other @ Operation::XorImmediate(_)
                    | other @ Operation::AndImmediate(_)
                    | other @ Operation::ShiftLeft(_)
                    | other @ Operation::ShiftRight(..)
                    | other @ Operation::Binary(_)
                    | other @ Operation::Load(..)
                    | other @ Operation::Store(..)
                    | other @ Operation::FloatLoad(..)
                    | other @ Operation::FloatStore(..)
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
                    | other @ Operation::LoadLocal(_)
                    | other @ Operation::StoreLocal(_)
                    | other @ Operation::LoadFloatLocal(_)
                    | other @ Operation::StoreFloatLocal(_)
                    | other @ Operation::AddressLocal(_)
                    | other @ Operation::AddressData(_)
                    | other @ Operation::Jump(_)
                    | other @ Operation::Call(_)
                    | other @ Operation::Branch(..)
                    | other @ Operation::Ecall
                    | other @ Operation::Trap => panic!("unexpected store op {other:?}"),
                }
            }
            selector.code.clear();
            selector.load_chunk_to_int(Fixed(A0), SECOND, 4, size);
            registers[A0 as usize] = 0xdead_beef;
            for instruction in &selector.code {
                match instruction.operation {
                    Operation::Load(Access::Byte, offset) => {
                        if let Fixed(destination) = instruction.destination {
                            registers[destination as usize] = u64::from(memory[offset as usize]);
                        }
                    }
                    Operation::ShiftLeft(sh) => {
                        if let (Fixed(destination), Fixed(left)) =
                            (instruction.destination, instruction.left)
                        {
                            registers[destination as usize] = registers[left as usize] << sh;
                        }
                    }
                    Operation::Binary(Alu::Or) => {
                        if let (Fixed(destination), Fixed(left), Fixed(right)) =
                            (instruction.destination, instruction.left, instruction.right)
                        {
                            registers[destination as usize] =
                                registers[left as usize] | registers[right as usize];
                        }
                    }
                    other @ Operation::Label(_)
                    | other @ Operation::Enter
                    | other @ Operation::Leave
                    | other @ Operation::Return
                    | other @ Operation::Constant(_)
                    | other @ Operation::AddImmediate(_)
                    | other @ Operation::XorImmediate(_)
                    | other @ Operation::AndImmediate(_)
                    | other @ Operation::ShiftRight(..)
                    | other @ Operation::Binary(_)
                    | other @ Operation::Load(..)
                    | other @ Operation::Store(..)
                    | other @ Operation::FloatLoad(..)
                    | other @ Operation::FloatStore(..)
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
                    | other @ Operation::LoadLocal(_)
                    | other @ Operation::StoreLocal(_)
                    | other @ Operation::LoadFloatLocal(_)
                    | other @ Operation::StoreFloatLocal(_)
                    | other @ Operation::AddressLocal(_)
                    | other @ Operation::AddressData(_)
                    | other @ Operation::Jump(_)
                    | other @ Operation::Call(_)
                    | other @ Operation::Branch(..)
                    | other @ Operation::Ecall
                    | other @ Operation::Trap => panic!("unexpected load op {other:?}"),
                }
            }
            assert_eq!(
                registers[A0 as usize], expected,
                "chunk roundtrip size={size}"
            );
        }

        // 2. Indirect sret return loads `sret` once directly into `a0`.
        selector.code.clear();
        let sret_placement = ValuePlacement {
            shape: ValueShape::integer(24, 8),
            locations: vec![ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(MachineRegister::RiscvX(A0)),
                copy_stack_byte_offset: None,
                byte_size: 24,
                alignment: 8,
            }],
        };
        selector
            .return_structural_place(place, Some(&sret_placement))
            .unwrap();
        assert_eq!(
            selector
                .code
                .iter()
                .filter(|instruction| matches!(instruction.operation, Operation::LoadLocal(1)))
                .count(),
            1
        );
        assert_eq!(selector.code[1].destination, Fixed(A0));

        // 3. Inline indirect argument copy computes `SP + 16` directly into `a1` once.
        selector.code.clear();
        let argument_placement = ValuePlacement {
            shape: ValueShape::integer(24, 8),
            locations: vec![ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(MachineRegister::RiscvX(A0 + 1)),
                copy_stack_byte_offset: Some(16),
                byte_size: 24,
                alignment: 8,
            }],
        };
        selector
            .marshal_structural_argument(place, &[], &[], &argument_placement)
            .unwrap();
        assert_eq!(
            selector
                .code
                .iter()
                .filter(|instruction| instruction.operation == Operation::AddImmediate(16))
                .count(),
            1
        );
        assert_eq!(selector.code[1].destination, Fixed(A0 + 1));
    }
}
