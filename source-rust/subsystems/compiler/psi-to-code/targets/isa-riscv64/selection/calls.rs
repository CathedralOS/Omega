//! LP64D scalar parameters use a0..a7 followed by aligned words at the
//! caller's sp. No argument register is an allocation candidate.
use super::*;
use calling_conventions::{
    MachineRegister, RISCV_ARGUMENT_REGISTERS, ValueLocation, ValuePlacement,
};
use legalized_operations::{
    LegalizedNormalizedForeignCall, LegalizedScalarArgument, LegalizedScalarCall,
    LegalizedScalarParameter, LegalizedValueDefinition,
};
use target_vocabulary::NativeCallTarget;

enum Argument {
    Register(u8),
    Stack(i64),
}

fn placement(placement: &ValuePlacement) -> Result<Argument, String> {
    match placement.locations.as_slice() {
        [
            ValueLocation::Register {
                register: MachineRegister::RiscvX(number),
                value_byte_offset: 0,
                ..
            },
        ] if RISCV_ARGUMENT_REGISTERS.contains(number) => Ok(Argument::Register(*number)),
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                ..
            },
        ] if stack_byte_offset.is_multiple_of(8) => {
            Ok(Argument::Stack(i64::from(*stack_byte_offset)))
        }
        _ => Err("unsupported linux_riscv64 scalar ABI placement".into()),
    }
}

impl Selector {
    pub(super) fn parameter(&mut self, parameter: &LegalizedScalarParameter) -> Result<(), String> {
        let register = match placement(&parameter.placement)? {
            Argument::Register(number) => Fixed(number),
            Argument::Stack(offset) => {
                self.unary(Operation::Load(Access::Double, offset), TEMP, Fixed(FP));
                TEMP
            }
        };
        self.normalize(Value(parameter.value), register, parameter.scalar_type);
        Ok(())
    }

    pub(super) fn outgoing(
        &mut self,
        destination: Register,
        source: Register,
        ty: ClosedScalarType,
    ) {
        if matches!(ty,ClosedScalarType::Integer(integer) if integer.bits()==32 && integer.sign()==IntegerSign::Unsigned)
        {
            self.unary(Operation::ShiftLeft(32), TEMP, source);
            self.unary(Operation::ShiftRight(32, true), destination, TEMP);
        } else {
            self.copy(destination, source);
        }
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
            || call.structural_result.is_some()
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
        let mut stack_bytes = 0;
        for argument in &call.arguments {
            if let Argument::Stack(offset) = placement(argument.placement())? {
                stack_bytes = stack_bytes.max((offset + 8 + 15) & !15);
            }
        }
        self.unary(Operation::AddImmediate(-stack_bytes), Fixed(SP), Fixed(SP));
        for argument in &call.arguments {
            let LegalizedScalarArgument::Scalar {
                source,
                placement: assigned,
            } = argument
            else {
                return Err("linux_riscv64 cannot pass aggregate arguments".into());
            };
            let scalar_type = ClosedScalarType::try_from(source.scalar_type)
                .map_err(|_| "open RISC-V argument type")?;
            match placement(assigned)? {
                Argument::Register(number) => {
                    self.outgoing(Fixed(number), Value(source.value), scalar_type)
                }
                Argument::Stack(offset) => {
                    self.outgoing(TEMP, Value(source.value), scalar_type);
                    self.emit(
                        Operation::Store(Access::Double, offset),
                        NONE,
                        Fixed(SP),
                        TEMP,
                    );
                }
            }
        }
        self.simple(Operation::Call(callee));
        self.unary(Operation::AddImmediate(stack_bytes), Fixed(SP), Fixed(SP));
        if let Some(result) = result {
            if !matches!(
                placement(
                    call.result_placement
                        .as_ref()
                        .ok_or("missing LP64D result")?
                )?,
                Argument::Register(A0)
            ) {
                return Err("invalid linux_riscv64 scalar result placement".into());
            }
            self.normalize(Value(result.value), Fixed(A0), result.scalar_type);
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
            || call.descriptor_input.is_some()
            || !matches!(binding.number, 64 | 93 | 94)
        {
            return Err("unsupported linux_riscv64 syscall binding".into());
        }
        let expected = if binding.number == 64 { 3 } else { 1 };
        let mut assigned = 0u8;
        for argument in &call.scalar_arguments {
            let Argument::Register(number) = placement(&argument.placement)? else {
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
        for argument in &call.structural_arguments {
            if binding.number != 64
                || !matches!(
                    argument.access,
                    terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow
                )
                || !argument.indices.is_empty()
                || !argument.path.is_empty()
                || argument.source_byte_offset != 0
                || !matches!(placement(&argument.destination)?, Argument::Register(11))
            {
                return Err("linux_riscv64 requires an unprojected scalar write buffer".into());
            }
            let local = self.local(argument.place)?;
            self.unary(Operation::AddressLocal(local), Fixed(A0 + 1), NONE);
            // A borrowed scalar authorizes only its declared extent. A
            // syscall count must never expose padding or the next frame slot.
            let in_bounds = self.label();
            self.constant(TEMP, i64::from(self.locals[local].1));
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
