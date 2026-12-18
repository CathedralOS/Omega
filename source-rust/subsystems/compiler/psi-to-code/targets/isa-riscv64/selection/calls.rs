//! LP64D calling convention: float scalars and 1–2 member HFAs use `fa0..fa7`
//! (and `fa0..fa1` for returns), integers and `<= 16`-byte aggregates use
//! `a0..a7` followed by 8-byte stack slots, and `> 16`-byte aggregates pass
//! and return indirectly (with indirect return pointer in `a0`).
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
use target_vocabulary::{LegalizedCallUnitParameter, NativeCallTarget};

enum ScalarLocation {
    IntRegister(u8),
    FloatRegister(u8),
    Stack(i64),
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
                        let move_op = match format {
                            IeeeFloatFormat::Binary32 => FloatMoveOp::SingleFromInt,
                            IeeeFloatFormat::Binary64 => FloatMoveOp::DoubleFromInt,
                        };
                        self.unary(
                            Operation::FloatMove(move_op),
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
            _ => {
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
                            let prec = if byte_size == 4 {
                                FloatPrecision::Single
                            } else {
                                FloatPrecision::Double
                            };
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
                        _ => return Err("unsupported RISC-V structural parameter location".into()),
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
            8 => self.emit(Operation::Store(Access::Double, offset), NONE, base, source),
            4 => self.emit(Operation::Store(Access::Word, offset), NONE, base, source),
            2 => self.emit(Operation::Store(Access::Half, offset), NONE, base, source),
            1 => self.emit(Operation::Store(Access::Byte, offset), NONE, base, source),
            n => {
                // Arbitrary 3/5/6/7-byte trailing fragment: store byte-by-byte.
                self.copy(THIRD, source);
                for byte_idx in 0..n {
                    self.emit(
                        Operation::Store(Access::Byte, offset + i64::from(byte_idx)),
                        NONE,
                        base,
                        THIRD,
                    );
                    if byte_idx + 1 < n {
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
            8 => self.unary(Operation::Load(Access::Double, offset), destination, base),
            4 => self.unary(Operation::Load(Access::Word, offset), destination, base),
            2 => self.unary(Operation::Load(Access::Half, offset), destination, base),
            1 => self.unary(Operation::Load(Access::Byte, offset), destination, base),
            n => {
                self.constant(destination, 0);
                for byte_idx in (0..n).rev() {
                    if byte_idx + 1 < n {
                        self.unary(Operation::ShiftLeft(8), destination, destination);
                    }
                    self.unary(
                        Operation::Load(Access::Byte, offset + i64::from(byte_idx)),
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
        ty: ClosedScalarType,
    ) {
        if matches!(ty, ClosedScalarType::Integer(integer) if integer.bits() == 32 && integer.sign() == IntegerSign::Unsigned)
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
                _ => {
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
                self.unary(Operation::LoadLocal(sret), TEMP, NONE);
                self.copy_bytes(TEMP, SECOND, *byte_size);
                // LP64D returns the sret pointer in a0.
                self.unary(Operation::LoadLocal(sret), Fixed(A0), NONE);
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
                            let prec = if byte_size == 4 {
                                FloatPrecision::Single
                            } else {
                                FloatPrecision::Double
                            };
                            self.unary(
                                Operation::FloatLoad(prec, i64::from(value_byte_offset)),
                                FixedFloat(number),
                                SECOND,
                            );
                        }
                        _ => return Err("unsupported RISC-V structural return placement".into()),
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
        let NativeCallTarget::Machine(callee) = call.target else {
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
        let mut stack_bytes = 0i64;
        for argument in &call.arguments {
            for location in &argument.placement().locations {
                match *location {
                    ValueLocation::Stack {
                        stack_byte_offset,
                        byte_size,
                        ..
                    } => {
                        let end = i64::from(stack_byte_offset) + i64::from(byte_size.max(8));
                        stack_bytes = stack_bytes.max((end + 15) & !15);
                    }
                    ValueLocation::Indirect {
                        pointer,
                        copy_stack_byte_offset,
                        byte_size,
                        ..
                    } => {
                        if let IndirectPointerLocation::Stack {
                            stack_byte_offset, ..
                        } = pointer
                        {
                            let end = i64::from(stack_byte_offset) + 8;
                            stack_bytes = stack_bytes.max((end + 15) & !15);
                        }
                        if let Some(copy_offset) = copy_stack_byte_offset {
                            let end = i64::from(copy_offset) + i64::from(byte_size);
                            stack_bytes = stack_bytes.max((end + 15) & !15);
                        }
                    }
                    ValueLocation::Register { .. } => {}
                }
            }
        }
        if stack_bytes > 0 {
            self.unary(Operation::AddImmediate(-stack_bytes), Fixed(SP), Fixed(SP));
        }

        // Pass indirect return buffer pointer in a0 if callee returns >16B aggregate.
        if let Some(res) = &call.structural_result
            && let Some(placement) = &call.result_placement
            && matches!(
                placement.locations.as_slice(),
                [ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(MachineRegister::RiscvX(10)),
                    ..
                }]
            )
        {
            let slot = self.local(res.place)?;
            self.unary(Operation::AddressLocal(slot), Fixed(A0), NONE);
        }

        // Marshal all arguments into their LP64D registers and outgoing stack slots.
        for argument in &call.arguments {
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
                                    let move_op = match format {
                                        IeeeFloatFormat::Binary32 => FloatMoveOp::IntFromSingle,
                                        IeeeFloatFormat::Binary64 => FloatMoveOp::IntFromDouble,
                                    };
                                    self.unary(
                                        Operation::FloatMove(move_op),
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
                        _ => match scalar_location(assigned)? {
                            ScalarLocation::IntRegister(number) => {
                                self.outgoing_scalar(
                                    Fixed(number),
                                    Value(source.value),
                                    scalar_type,
                                );
                            }
                            ScalarLocation::Stack(offset) => {
                                self.outgoing_scalar(TEMP, Value(source.value), scalar_type);
                                self.emit(
                                    Operation::Store(Access::Double, offset),
                                    NONE,
                                    Fixed(SP),
                                    TEMP,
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
                _ => {
                    if !matches!(scalar_location(placement)?, ScalarLocation::IntRegister(A0)) {
                        return Err("invalid linux_riscv64 scalar result placement".into());
                    }
                    self.normalize(Value(result.value), Fixed(A0), result.scalar_type);
                }
            }
        } else if let Some(res) = &call.structural_result
            && let Some(placement) = &call.result_placement
        {
            match placement.locations.as_slice() {
                [] | [ValueLocation::Indirect { .. }] => {
                    // Indirect sret callee already wrote directly into res.place.
                }
                locations => {
                    let slot = self.local(res.place)?;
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
                                let prec = if byte_size == 4 {
                                    FloatPrecision::Single
                                } else {
                                    FloatPrecision::Double
                                };
                                self.emit(
                                    Operation::FloatStore(prec, i64::from(value_byte_offset)),
                                    NONE,
                                    SECOND,
                                    FixedFloat(number),
                                );
                            }
                            _ => {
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
                let ptr_reg = if let Some(copy_offset) = *copy_stack_byte_offset {
                    self.unary(
                        Operation::AddImmediate(i64::from(copy_offset)),
                        TEMP,
                        Fixed(SP),
                    );
                    self.copy_bytes(TEMP, SECOND, *byte_size);
                    self.unary(
                        Operation::AddImmediate(i64::from(copy_offset)),
                        TEMP,
                        Fixed(SP),
                    );
                    TEMP
                } else {
                    SECOND
                };
                match pointer {
                    IndirectPointerLocation::Register(MachineRegister::RiscvX(number)) => {
                        self.copy(Fixed(*number), ptr_reg);
                    }
                    IndirectPointerLocation::Stack {
                        stack_byte_offset, ..
                    } => {
                        self.emit(
                            Operation::Store(Access::Double, i64::from(*stack_byte_offset)),
                            NONE,
                            Fixed(SP),
                            ptr_reg,
                        );
                    }
                    _ => return Err("unsupported RISC-V indirect argument pointer".into()),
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
                            let prec = if byte_size == 4 {
                                FloatPrecision::Single
                            } else {
                                FloatPrecision::Double
                            };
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
                        _ => return Err("unsupported RISC-V structural argument location".into()),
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
        if binding.target != target::TargetProfile::LinuxRiscv64
            || !call.binding.matches_execution(call.provider_execution)
            || !call.binding.has_valid_entry_mechanism()
            || !call.callbacks.is_empty()
            || call.suspension_crossing.is_some()
            || !matches!(binding.number, 64 | 93 | 94)
        {
            return Err("unsupported linux_riscv64 syscall binding".into());
        }
        let expected = if binding.number == 64 { 3 } else { 1 };
        let mut assigned = 0u8;
        for argument in &call.scalar_arguments {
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
        for (arg_idx, argument) in call.structural_arguments.iter().enumerate() {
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
            let arg_indices = call
                .structural_indices
                .get(arg_idx)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let slot = self.local_slot(argument.place)?;
            let is_view = self.is_view_or_byte_sequence_place(slot);
            if is_view && argument.path.is_empty() && arg_indices.is_empty() {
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
                self.address_of_path(argument.place, &argument.path, arg_indices, Fixed(A0 + 1))?;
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
        if assigned != (1 << expected) - 1
            || call.scalar_arguments.len() + call.structural_arguments.len() != expected
        {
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
