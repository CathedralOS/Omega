// Executes modeled processor-state operations (system registers, MSRs, port reads, interrupt control, GDT, segment reloads, and task register activation).

use super::*;

impl<'artifact> TerminalExecution<'artifact> {
    pub fn processor_state(&self) -> Option<&crate::TerminalProcessorStateEnvironment> {
        self.processor_state.as_ref()
    }

    pub fn x86_flags(&self) -> Option<crate::TerminalX86FlagsEnvironment> {
        self.x86_flags
    }

    fn unsupported_register_access(
        operation: terminal_psi::RegisterOperation,
    ) -> TerminalInterpretError {
        TerminalInterpretError::UnsupportedCapability(
            crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                operation,
            },
        )
    }

    pub(super) fn execute_system_register_read(
        &mut self,
        operation: &terminal_psi::Operation,
        register: terminal_psi::SystemRegister,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let value = self
            .processor_state
            .as_ref()
            .and_then(|model| model.system_register(register))
            .ok_or_else(|| {
                Self::unsupported_register_access(terminal_psi::RegisterOperation::SystemRead(
                    register,
                ))
            })?;
        let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
        if scalar_type
            != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .map_err(|_| malformed())?
        {
            return Err(malformed());
        }
        self.store_scalar(
            operation,
            TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(value.into()),
            },
        )
    }

    pub(super) fn execute_system_register_write(
        &mut self,
        operation: &terminal_psi::Operation,
        register: terminal_psi::SystemRegister,
        value: ValueId,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
            return Err(malformed());
        }
        let carrier = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .map_err(|_| malformed())?;
        let written = self.unsigned_integer_value(value, carrier)?;
        let updated = self
            .processor_state
            .as_mut()
            .is_some_and(|model| model.write_system_register(register, written));
        if !updated {
            return Err(Self::unsupported_register_access(
                terminal_psi::RegisterOperation::SystemWrite(register),
            ));
        }
        Ok(OperationFlow::Advance)
    }

    pub(super) fn execute_interrupt_control(
        &mut self,
        operation: &terminal_psi::Operation,
        kind: language_core::inline_assembly::AsmInterruptControlKind,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
            return Err(malformed());
        }
        let permitted = self
            .processor_state
            .as_ref()
            .is_some_and(|model| model.supports_interrupt_control());
        let Some(mut flags) = self.x86_flags.filter(|_| permitted) else {
            return Err(Self::unsupported_register_access(
                terminal_psi::RegisterOperation::InterruptControl(kind),
            ));
        };
        flags.set_interrupt_flag(matches!(
            kind,
            language_core::inline_assembly::AsmInterruptControlKind::Enable
        ));
        self.x86_flags = Some(flags);
        Ok(OperationFlow::Advance)
    }

    pub(super) fn execute_msr_read(
        &mut self,
        operation: &terminal_psi::Operation,
        index: ValueId,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let carrier = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .map_err(|_| malformed())?;
        let msr =
            u32::try_from(self.unsigned_integer_value(index, carrier)?).map_err(|_| malformed())?;
        let value = self
            .processor_state
            .as_ref()
            .and_then(|model| model.model_specific_register(msr))
            .ok_or_else(|| {
                Self::unsupported_register_access(
                    terminal_psi::RegisterOperation::ModelSpecificRead,
                )
            })?;
        let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
        if scalar_type
            != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .map_err(|_| malformed())?
        {
            return Err(malformed());
        }
        self.store_scalar(
            operation,
            TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(value.into()),
            },
        )
    }

    pub(super) fn execute_msr_write(
        &mut self,
        operation: &terminal_psi::Operation,
        index: ValueId,
        value: ValueId,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
            return Err(malformed());
        }
        let u32_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .map_err(|_| malformed())?;
        let u64_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .map_err(|_| malformed())?;
        let msr =
            u32::try_from(self.unsigned_integer_value(index, u32_ty)?).map_err(|_| malformed())?;
        let written = self.unsigned_integer_value(value, u64_ty)?;
        let updated = self
            .processor_state
            .as_mut()
            .is_some_and(|model| model.write_model_specific_register(msr, written));
        if !updated {
            return Err(Self::unsupported_register_access(
                terminal_psi::RegisterOperation::ModelSpecificWrite,
            ));
        }
        Ok(OperationFlow::Advance)
    }

    pub(super) fn execute_port_read(
        &mut self,
        operation: &terminal_psi::Operation,
        port: ValueId,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let u16_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
            .map_err(|_| malformed())?;
        let port_number =
            u16::try_from(self.unsigned_integer_value(port, u16_ty)?).map_err(|_| malformed())?;
        let byte = self
            .processor_state
            .as_ref()
            .and_then(|model| model.read_port_input(port_number))
            .ok_or_else(|| {
                Self::unsupported_register_access(terminal_psi::RegisterOperation::PortRead)
            })?;
        let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
        if scalar_type
            != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .map_err(|_| malformed())?
        {
            return Err(malformed());
        }
        self.store_scalar(
            operation,
            TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(byte.into()),
            },
        )
    }

    fn read_ten_hardware_bytes(
        &self,
        source: &terminal_psi::StructuralArgument,
    ) -> Result<[u8; 10], TerminalInterpretError> {
        let u8_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .map_err(|_| malformed())?;
        let mut bytes = [0u8; 10];
        if source.path.is_empty() {
            for (index, slot) in bytes.iter_mut().enumerate() {
                let path = [terminal_psi::StructuralPathSegment::FixedIndex(
                    index as u64,
                )];
                let TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(value),
                    ..
                } = self.read_primitive_place(
                    source.place,
                    &path,
                    semantic_vocabulary::ScalarType::Integer(u8_ty),
                )?
                else {
                    return Err(malformed());
                };
                *slot = u8::try_from(value).map_err(|_| malformed())?;
            }
        } else {
            let mut path = Vec::with_capacity(source.path.len() + 1);
            path.extend_from_slice(&source.path);
            path.push(terminal_psi::StructuralPathSegment::FixedIndex(0));
            let last = path.len() - 1;
            for (index, slot) in bytes.iter_mut().enumerate() {
                path[last] = terminal_psi::StructuralPathSegment::FixedIndex(index as u64);
                let TerminalScalarValue::Integer {
                    value: IntegerValue::Unsigned(value),
                    ..
                } = self.read_primitive_place(
                    source.place,
                    &path,
                    semantic_vocabulary::ScalarType::Integer(u8_ty),
                )?
                else {
                    return Err(malformed());
                };
                *slot = u8::try_from(value).map_err(|_| malformed())?;
            }
        }
        Ok(bytes)
    }

    fn write_ten_hardware_bytes(
        &mut self,
        destination: &terminal_psi::StructuralArgument,
        bytes: [u8; 10],
    ) -> Result<(), TerminalInterpretError> {
        let u8_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .map_err(|_| malformed())?;
        if destination.path.is_empty() {
            for (index, byte) in bytes.into_iter().enumerate() {
                let path = [terminal_psi::StructuralPathSegment::FixedIndex(
                    index as u64,
                )];
                self.store_primitive_place(
                    destination.place,
                    &path,
                    TerminalScalarValue::Integer {
                        scalar_type: u8_ty,
                        value: IntegerValue::Unsigned(byte.into()),
                    },
                )?;
            }
        } else {
            let mut path = Vec::with_capacity(destination.path.len() + 1);
            path.extend_from_slice(&destination.path);
            path.push(terminal_psi::StructuralPathSegment::FixedIndex(0));
            let last = path.len() - 1;
            for (index, byte) in bytes.into_iter().enumerate() {
                path[last] = terminal_psi::StructuralPathSegment::FixedIndex(index as u64);
                self.store_primitive_place(
                    destination.place,
                    &path,
                    TerminalScalarValue::Integer {
                        scalar_type: u8_ty,
                        value: IntegerValue::Unsigned(byte.into()),
                    },
                )?;
            }
        }
        Ok(())
    }

    fn read_gdt_entry(
        &self,
        gdt: &terminal_psi::StructuralArgument,
        index: u64,
    ) -> Result<u64, TerminalInterpretError> {
        let u64_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .map_err(|_| malformed())?;
        let scalar = if gdt.path.is_empty() {
            let path = [terminal_psi::StructuralPathSegment::FixedIndex(index)];
            self.read_primitive_place(
                gdt.place,
                &path,
                semantic_vocabulary::ScalarType::Integer(u64_ty),
            )?
        } else {
            let mut path = Vec::with_capacity(gdt.path.len() + 1);
            path.extend_from_slice(&gdt.path);
            path.push(terminal_psi::StructuralPathSegment::FixedIndex(index));
            self.read_primitive_place(
                gdt.place,
                &path,
                semantic_vocabulary::ScalarType::Integer(u64_ty),
            )?
        };
        let TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(value),
            ..
        } = scalar
        else {
            return Err(malformed());
        };
        u64::try_from(value).map_err(|_| malformed())
    }

    fn write_gdt_entry(
        &mut self,
        gdt: &terminal_psi::StructuralArgument,
        index: u64,
        entry: u64,
    ) -> Result<(), TerminalInterpretError> {
        let u64_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .map_err(|_| malformed())?;
        let value = TerminalScalarValue::Integer {
            scalar_type: u64_ty,
            value: IntegerValue::Unsigned(entry.into()),
        };
        if gdt.path.is_empty() {
            let path = [terminal_psi::StructuralPathSegment::FixedIndex(index)];
            self.store_primitive_place(gdt.place, &path, value)
        } else {
            let mut path = Vec::with_capacity(gdt.path.len() + 1);
            path.extend_from_slice(&gdt.path);
            path.push(terminal_psi::StructuralPathSegment::FixedIndex(index));
            self.store_primitive_place(gdt.place, &path, value)
        }
    }

    pub(super) fn execute_global_descriptor_table(
        &mut self,
        operation: &terminal_psi::Operation,
        action: terminal_psi::GlobalDescriptorTableOperation,
        source: &terminal_psi::StructuralArgument,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
            return Err(malformed());
        }
        match action {
            terminal_psi::GlobalDescriptorTableOperation::Store => {
                let bytes = self
                    .processor_state
                    .as_ref()
                    .and_then(|model| model.descriptor_tables())
                    .ok_or_else(|| {
                        Self::unsupported_register_access(
                            terminal_psi::RegisterOperation::GlobalDescriptorTable(action),
                        )
                    })?
                    .gdtr_bytes();
                self.write_ten_hardware_bytes(source, bytes)?;
            }
            terminal_psi::GlobalDescriptorTableOperation::Load => {
                let bytes = self.read_ten_hardware_bytes(source)?;
                let tables = self
                    .processor_state
                    .as_mut()
                    .and_then(|model| model.descriptor_tables_mut())
                    .ok_or_else(|| {
                        Self::unsupported_register_access(
                            terminal_psi::RegisterOperation::GlobalDescriptorTable(action),
                        )
                    })?;
                tables.load_gdtr_bytes(bytes);
            }
        }
        Ok(OperationFlow::Advance)
    }

    pub(super) fn execute_read_task_register(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let selector = self
            .processor_state
            .as_ref()
            .and_then(|model| model.descriptor_tables())
            .ok_or_else(|| {
                Self::unsupported_register_access(terminal_psi::RegisterOperation::TaskRegisterRead)
            })?
            .task_register;
        let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
        if scalar_type
            != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
                .map_err(|_| malformed())?
        {
            return Err(malformed());
        }
        self.store_scalar(
            operation,
            TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(selector.into()),
            },
        )
    }

    pub(super) fn execute_read_segment_selector(
        &mut self,
        operation: &terminal_psi::Operation,
        register: terminal_psi::SegmentRegister,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let selector = self
            .processor_state
            .as_ref()
            .and_then(|model| model.descriptor_tables())
            .ok_or_else(|| {
                Self::unsupported_register_access(terminal_psi::RegisterOperation::SegmentRead(
                    register,
                ))
            })?
            .segment_selector(register);
        let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
        if scalar_type
            != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
                .map_err(|_| malformed())?
        {
            return Err(malformed());
        }
        self.store_scalar(
            operation,
            TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(selector.into()),
            },
        )
    }

    pub(super) fn execute_reload_segment_descriptors(
        &mut self,
        operation: &terminal_psi::Operation,
        entries: u16,
        kind: terminal_psi::SegmentReload,
        gdt: &terminal_psi::StructuralArgument,
        selector: ValueId,
        scratch: &terminal_psi::StructuralArgument,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let u8_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .map_err(|_| malformed())?;
        let u16_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
            .map_err(|_| malformed())?;
        let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
        if scalar_type != u8_ty {
            return Err(malformed());
        }
        let selector_value = u16::try_from(self.unsigned_integer_value(selector, u16_ty)?)
            .map_err(|_| malformed())?;
        let flags = self.x86_flags.ok_or_else(|| {
            Self::unsupported_register_access(terminal_psi::RegisterOperation::SegmentReload(kind))
        })?;
        let (tables, cr4) = {
            let model = self.processor_state.as_ref().ok_or_else(|| {
                Self::unsupported_register_access(terminal_psi::RegisterOperation::SegmentReload(
                    kind,
                ))
            })?;
            let tables = model.descriptor_tables().ok_or_else(|| {
                Self::unsupported_register_access(terminal_psi::RegisterOperation::SegmentReload(
                    kind,
                ))
            })?;
            let cr4 = if kind == terminal_psi::SegmentReload::Code {
                Some(
                    model
                        .system_register(terminal_psi::SystemRegister::Control(
                            language_core::inline_assembly::AsmControlRegister::Cr4,
                        ))
                        .ok_or_else(|| {
                            Self::unsupported_register_access(
                                terminal_psi::RegisterOperation::SegmentReload(kind),
                            )
                        })?,
                )
            } else {
                None
            };
            (tables, cr4)
        };
        let gdt_base = self.encoded_storage_address(gdt)?;
        let byte_count = u32::from(entries) * 8;
        let mut accepted = false;
        // Require CPL 0 (`CS & 3 == 0`), interrupts masked, and CR4.CET (bit 23)
        // clear on code reloads before checking GDTR bounds and descriptor access/flag bits.
        if tables.code_segment & 3 == 0
            && !flags.interrupts_enabled()
            && !cr4.is_some_and(|value| value & (1 << 23) != 0)
        {
            self.write_ten_hardware_bytes(scratch, tables.gdtr_bytes())?;
            let gdtr_ok =
                u32::from(tables.gdtr_limit) + 1 == byte_count && tables.gdtr_base == gdt_base;
            let offset = u32::from(selector_value);
            if gdtr_ok && selector_value & 7 == 0 && selector_value != 0 && offset + 8 <= byte_count
            {
                let descriptor = self.read_gdt_entry(gdt, u64::from(selector_value / 8))?;
                let bytes = descriptor.to_le_bytes();
                let (m5, v5, m6, v6) = match kind {
                    terminal_psi::SegmentReload::Code => (0xf8u8, 0x98u8, 0x60u8, 0x20u8),
                    terminal_psi::SegmentReload::Data => (0xfau8, 0x92u8, 0x20u8, 0x00u8),
                };
                if bytes[5] & m5 == v5 && bytes[6] & m6 == v6 {
                    let tables_mut = self
                        .processor_state
                        .as_mut()
                        .and_then(|model| model.descriptor_tables_mut())
                        .ok_or_else(malformed)?;
                    match kind {
                        terminal_psi::SegmentReload::Code => {
                            tables_mut.code_segment = selector_value;
                        }
                        terminal_psi::SegmentReload::Data => {
                            tables_mut.data_segment = selector_value;
                            tables_mut.extra_segment = selector_value;
                            tables_mut.stack_segment = selector_value;
                            tables_mut.fs_segment = 0;
                            tables_mut.gs_segment = 0;
                        }
                    }
                    accepted = true;
                }
            }
        }
        self.store_scalar(
            operation,
            TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(u128::from(u8::from(accepted))),
            },
        )
    }

    pub(super) fn execute_activate_task_register(
        &mut self,
        operation: &terminal_psi::Operation,
        entries: u16,
        gdt: &terminal_psi::StructuralArgument,
        task_state: &terminal_psi::StructuralArgument,
        selector: ValueId,
        scratch: &terminal_psi::StructuralArgument,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let u8_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .map_err(|_| malformed())?;
        let u16_ty = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 16)
            .map_err(|_| malformed())?;
        let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
        if scalar_type != u8_ty {
            return Err(malformed());
        }
        let selector_value = u16::try_from(self.unsigned_integer_value(selector, u16_ty)?)
            .map_err(|_| malformed())?;
        let flags = self.x86_flags.ok_or_else(|| {
            Self::unsupported_register_access(terminal_psi::RegisterOperation::TaskRegisterActivate)
        })?;
        let tables = self
            .processor_state
            .as_ref()
            .and_then(|model| model.descriptor_tables())
            .ok_or_else(|| {
                Self::unsupported_register_access(
                    terminal_psi::RegisterOperation::TaskRegisterActivate,
                )
            })?;
        let gdt_base = self.encoded_storage_address(gdt)?;
        let tss_base = self.encoded_storage_address(task_state)?;
        let byte_count = u32::from(entries) * 8;
        let mut accepted = false;
        if tables.code_segment & 3 == 0 && !flags.interrupts_enabled() {
            self.write_ten_hardware_bytes(scratch, tables.gdtr_bytes())?;
            let gdtr_ok =
                u32::from(tables.gdtr_limit) + 1 == byte_count && tables.gdtr_base == gdt_base;
            let offset = u32::from(selector_value & 0xfff8);
            if gdtr_ok && selector_value & 4 == 0 && offset != 0 && offset + 16 <= byte_count {
                let slot = u64::from(offset / 8);
                let low_entry = self.read_gdt_entry(gdt, slot)?;
                let high_entry = self.read_gdt_entry(gdt, slot + 1)?;
                let mut desc = [0u8; 16];
                desc[0..8].copy_from_slice(&low_entry.to_le_bytes());
                desc[8..16].copy_from_slice(&high_entry.to_le_bytes());
                // Validate the 16-byte 64-bit available TSS descriptor (limit 103,
                // type 0x9 / present, zero upper reserved dword, base == tss_base),
                // then set the busy bit (bit 41, `0x02 << 40`) in the GDT entry as hardware `ltr` does.
                let limit_ok = u16::from_le_bytes([desc[0], desc[1]]) == 103;
                let access_ok = desc[5] & 0x9f == 0x89;
                let flags_ok = desc[6] & 0xef == 0;
                let reserved_ok = u32::from_le_bytes([desc[12], desc[13], desc[14], desc[15]]) == 0;
                let base = u64::from(desc[2])
                    | (u64::from(desc[3]) << 8)
                    | (u64::from(desc[4]) << 16)
                    | (u64::from(desc[7]) << 24)
                    | (u64::from(u32::from_le_bytes([desc[8], desc[9], desc[10], desc[11]])) << 32);
                if limit_ok && access_ok && flags_ok && reserved_ok && base == tss_base {
                    self.write_gdt_entry(gdt, slot, low_entry | (0x02u64 << 40))?;
                    let tables_mut = self
                        .processor_state
                        .as_mut()
                        .and_then(|model| model.descriptor_tables_mut())
                        .ok_or_else(malformed)?;
                    tables_mut.task_register = selector_value;
                    accepted = true;
                }
            }
        }
        self.store_scalar(
            operation,
            TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(u128::from(u8::from(accepted))),
            },
        )
    }
}
