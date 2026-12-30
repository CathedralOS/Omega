//! Variable-length GPR forms. The ISA supplies one effects template per
//! operand/effect shape. All register fields are packed across 16 lanes
//! before the variable-length prefix and displacement writes.
use super::*;
use selected_instructions::MachineEncodedEffects;

const LANES: usize = 16;

#[derive(Clone, Copy)]
struct Form {
    register: u8,
    index: u8,
    base: u8,
    mode: u8,
    scale: u8,
    wide: bool,
    sib: bool,
    force_rex: bool,
    opcode: u8,
    escape: bool,
    word: bool,
    copy: Option<(u8, u8)>,
    immediate: i32,
    width: u8,
}

impl Form {
    fn new(opcode: u8, register: u8, base: u8) -> Self {
        Self {
            register,
            index: 0,
            base,
            mode: 3,
            scale: 0,
            wide: true,
            sib: false,
            force_rex: false,
            opcode,
            escape: false,
            word: false,
            copy: None,
            immediate: 0,
            width: 0,
        }
    }
    fn with_copy(mut self, source: u8, destination: u8) -> Self {
        self.copy = (source != destination).then_some((source, destination));
        self
    }
    fn displacement(&mut self, value: i32, omit_zero: bool) {
        self.immediate = value;
        (self.mode, self.width) = if omit_zero && value == 0 && self.base & 7 != 5 {
            (0, 0)
        } else if i8::try_from(value).is_ok() {
            (1, 1)
        } else {
            (2, 4)
        };
    }
    fn sum(left: u8, right: u8, result: u8) -> Self {
        let (base, index) = if left & 7 == 5 && right & 7 != 5 {
            (right, left)
        } else {
            (left, right)
        };
        let mut form = Self::new(0x8d, result, base);
        form.sib = true;
        form.index = index;
        form.displacement(0, true);
        form
    }
    fn write(self, bytes: &mut Vec<u8>, rex: u8, modrm: u8, sib: u8) {
        if let Some((source, destination)) = self.copy {
            let prefix =
                0x40 | ((self.wide as u8) << 3) | ((source >> 3) << 2) | (destination >> 3);
            if prefix != 0x40 {
                bytes.push(prefix);
            }
            bytes.extend([0x89, 0xc0 | ((source & 7) << 3) | (destination & 7)]);
        }
        if self.word {
            bytes.push(0x66);
        }
        if rex != 0x40 || self.force_rex {
            bytes.push(rex);
        }
        if self.escape {
            bytes.push(0x0f);
        }
        bytes.push(self.opcode);
        if self.mode <= 3 {
            bytes.push(modrm);
        }
        if self.sib {
            bytes.push(sib);
        }
        bytes.extend_from_slice(&self.immediate.to_le_bytes()[..usize::from(self.width)]);
    }
}

pub(super) struct Tile {
    forms: [Form; LANES],
    indirect: [Option<[u8; 24]>; LANES],
    rows: [u32; LANES],
    minimum: [u16; LANES],
    maximum: [u16; LANES],
    len: usize,
    effects: [Option<MachineEncodedEffects>; 10],
}
impl Tile {
    pub(super) fn new() -> Self {
        Self {
            indirect: [None; LANES],
            forms: [Form::new(0, 0, 0); LANES],
            rows: [0; LANES],
            minimum: [0; LANES],
            maximum: [0; LANES],
            len: 0,
            effects: std::array::from_fn(|_| None),
        }
    }
    pub(super) fn reset(&mut self) {
        self.indirect[..self.len].fill(None);
        self.len = 0;
    }
    pub(super) fn flush(
        &mut self,
        rows: &mut [SelectedFormEncodingRow],
        store: &mut SelectedFormEncodedRowStore,
    ) -> Result<(), Error> {
        let count = std::mem::take(&mut self.len);
        if count == 0 {
            return Ok(());
        }
        let mut rex = [0; LANES];
        let mut modrm = [0; LANES];
        let mut sib = [0; LANES];
        let mut sizes = [0; LANES];
        for lane in 0..LANES {
            let form = self.forms[lane];
            rex[lane] = 0x40
                | ((form.wide as u8) << 3)
                | ((form.register >> 3) << 2)
                | ((form.index >> 3) << 1)
                | (form.base >> 3);
            modrm[lane] = (form.mode << 6)
                | ((form.register & 7) << 3)
                | if form.sib { 4 } else { form.base & 7 };
            sib[lane] = (form.scale << 6) | ((form.index & 7) << 3) | (form.base & 7);
        }
        let bytes = store.bytes_buffer_mut();
        bytes.reserve(count * 12);
        for lane in 0..count {
            let start = bytes.len();
            if let Some(template) = self.indirect[lane].take() {
                bytes.extend(template);
            } else {
                self.forms[lane].write(bytes, rex[lane], modrm[lane], sib[lane]);
            }
            sizes[lane] = (bytes.len() - start) as u16;
            rows[self.rows[lane] as usize].code = SelectedFormEncodedByteSpan {
                offset: start as u32,
                byte_count: u32::from(sizes[lane]),
            };
        }
        if let Some(bad) = validate_declared_sizes_batch(
            &sizes[..count],
            &self.minimum[..count],
            &self.maximum[..count],
        ) {
            return Err(Error::SizeDeclarationMismatch(
                rows[self.rows[bad] as usize].instruction,
            ));
        }
        Ok(())
    }
}

fn condition_code(condition: selected_instructions::SelectI64Condition) -> u8 {
    use selected_instructions::SelectI64Condition as C;
    match condition {
        C::Equal => 4,
        C::NotEqual => 5,
        C::U64LessThan => 2,
        C::U64GreaterOrEqual => 3,
        C::U64LessOrEqual => 6,
        C::U64GreaterThan => 7,
        C::I64LessThan => 12,
        C::I64GreaterOrEqual => 13,
        C::I64LessOrEqual => 14,
        C::I64GreaterThan => 15,
    }
}

impl WorkerBatchState {
    pub(super) fn try_variable_form(
        &mut self,
        target: NativeTarget,
        selected: &SelectedInstruction,
        machine: &PostAllocationMachineInstruction<'_>,
        physical: &ValidatedPhysicalRegisterModel,
        address: Option<ResolvedPhysicalAddress>,
    ) -> Result<bool, Error> {
        let kind = selected.kind;
        let key = machine.alternative.key;
        let operands = machine.operands;
        if let Kind::CallScalar { target: callee } = kind {
            if address.is_some() {
                return Ok(false);
            }
            let views = row_encoding::InlineViews::from_machine(machine);
            let mut form = Form::new(0, 0, 0);
            let mut indirect = None;
            let direct;
            let dynamic;
            let (effects, state) = if callee.indirect_code_offset().is_some() {
                let (bytes, effects) = isa_x86_64::encode_x86_64_selected_dynamic_call_template(
                    target,
                    physical,
                    kind,
                    key,
                    views.as_slice(),
                    &machine.alternative.encoded,
                )
                .map_err(Error::X86_64ScalarCall)?;
                dynamic = effects;
                indirect = Some(bytes.try_into().map_err(|_| Error::ArtifactMismatch)?);
                (&dynamic, SelectedFormEncodingState::Encoded)
            } else {
                direct = isa_x86_64::encode_x86_64_selected_scalar_call_template(
                    target,
                    selected.constraint,
                    physical,
                    kind,
                    key,
                    views.as_slice(),
                    &machine.alternative.encoded,
                )
                .map_err(Error::X86_64ScalarCall)?;
                form.opcode = direct.bytes()[0];
                form.mode = 4;
                form.wide = false;
                form.width = 4;
                (
                    direct.effects(),
                    row_encoding::x86_call_state(direct.fixup()),
                )
            };
            let reads = row_encoding::InlineViews::resolve_operands(
                machine,
                &effects.external_operand_reads,
            )
            .ok_or(Error::OperandFootprintMismatch(selected.id))?;
            let writes = row_encoding::InlineViews::resolve_operands(
                machine,
                &effects.external_operand_writes,
            )
            .ok_or(Error::OperandFootprintMismatch(selected.id))?;
            if *effects != machine.alternative.encoded {
                return Err(Error::ImplicitFootprintMismatch(selected.id));
            }
            let handle =
                self.encoded
                    .intern_footprint_parts(reads.as_slice(), writes.as_slice(), effects);
            self.variable.indirect[self.variable.len] = indirect;
            self.enqueue_form(selected.id, machine, form, handle, state, None)?;
            return Ok(true);
        }
        let mut codes = [0u8; 3];
        if !(2..=3).contains(&operands.len()) || key.variant != 0 {
            return Ok(false);
        }
        for (position, operand) in operands.iter().enumerate() {
            if usize::from(operand.operand) != position {
                return Ok(false);
            }
            let Some(code) = canonical_gpr64_code(operand.view) else {
                return Ok(false);
            };
            codes[position] = code;
        }
        let [left, right, result] = codes;
        let binary = |opcode| {
            if result == left {
                Form::new(opcode, right, result)
            } else if result == right {
                Form::new(opcode, left, result)
            } else {
                Form::new(opcode, right, result).with_copy(left, result)
            }
        };
        let add = |value| {
            let mut form = Form::new(0x8d, right, left);
            form.sib = left & 7 == 4;
            if form.sib {
                form.index = 4;
            }
            form.displacement(value, false);
            form
        };
        let extend = |opcode, wide| {
            let mut form = Form::new(opcode, right, left);
            form.wide = wide;
            form.escape = opcode != 0x63;
            form.force_rex = opcode == 0xb6 && left >= 4;
            form
        };
        let shift_form = |extension, shift| {
            let mut form = Form::new(if shift == 1 { 0xd1 } else { 0xc1 }, extension, right)
                .with_copy(left, right);
            form.width = u8::from(shift != 1);
            form.immediate = i32::from(shift);
            form
        };
        let bitwise = |extension, immediate: i32| {
            let short = i8::try_from(immediate).is_ok();
            let mut form =
                Form::new(if short { 0x83 } else { 0x81 }, extension, right).with_copy(left, right);
            form.wide = extension != 4 || immediate < 0;
            if !short && right == 0 {
                form.mode = 4;
                form.opcode = 5 | (extension << 3);
            }
            form.width = if short { 1 } else { 4 };
            form.immediate = immediate;
            form
        };
        // Each shape has invariant register roles, implicit effects and memory width.
        // Reject unrecognized shapes here so the exhaustive row router validates them.
        #[allow(clippy::wildcard_enum_match_arm)]
        let (family, shape, form) = match kind {
            Kind::WrappingAddI64 => (Family::WrappingAddI64, 0, Form::sum(left, right, result)),
            Kind::ExactAddI64 { .. } => (Family::ExactAddI64, 0, Form::sum(left, right, result)),
            Kind::WrappingAddI64Immediate { offset } => {
                (Family::WrappingAddI64Immediate, 1, add(offset))
            }
            Kind::ExactAddI64Immediate { immediate, .. } => {
                let IntegerValue::Unsigned(raw) = immediate.into_integer_value() else {
                    return Ok(false);
                };
                let Ok(value) = i32::try_from(raw) else {
                    return Ok(false);
                };
                (Family::ExactAddI64Immediate, 1, add(value))
            }
            Kind::BitwiseAndI64 => (Family::BitwiseAndI64, 2, binary(0x21)),
            Kind::BitwiseOrI64 => (Family::BitwiseOrI64, 2, binary(0x09)),
            Kind::BitwiseXorI64 => (Family::BitwiseXorI64, 2, binary(0x31)),
            Kind::BitwiseAndI64Immediate { mask } => {
                let Ok(value) = i32::try_from(mask as i64) else {
                    return Ok(false);
                };
                (Family::BitwiseAndI64Immediate, 3, bitwise(4, value))
            }
            Kind::BitwiseOrI64Immediate { mask } => {
                let Ok(value) = i32::try_from(mask as i64) else {
                    return Ok(false);
                };
                (Family::BitwiseOrI64Immediate, 3, bitwise(1, value))
            }
            Kind::BitwiseXorI64Immediate { mask } => {
                let Ok(value) = i32::try_from(mask as i64) else {
                    return Ok(false);
                };
                (Family::BitwiseXorI64Immediate, 3, bitwise(6, value))
            }
            Kind::BitwiseAndI64Mask {
                width: width @ 1..=31,
            } => (
                Family::BitwiseAndI64Mask,
                3,
                bitwise(4, ((1u32 << width) - 1) as i32),
            ),
            Kind::ShiftLeftI64Immediate {
                shift: shift @ 1..=63,
            } => {
                let form = if left == right || shift >= 4 {
                    shift_form(4, shift)
                } else if shift == 1 {
                    Form::sum(left, left, right)
                } else {
                    let mut form = Form::new(0x8d, right, 5);
                    form.mode = 0;
                    form.scale = shift;
                    form.index = left;
                    form.sib = true;
                    form.width = 4;
                    form
                };
                (Family::ShiftLeftI64Immediate, 3, form)
            }
            Kind::ShiftRightI64Immediate {
                shift: shift @ 1..=63,
            } => (Family::ShiftRightI64Immediate, 3, shift_form(7, shift)),
            Kind::ShiftRightU64Immediate {
                shift: shift @ 1..=63,
            } => (Family::ShiftRightU64Immediate, 3, shift_form(5, shift)),
            Kind::ZeroExtendU8 => (Family::ZeroExtendU8, 1, extend(0xb6, false)),
            Kind::ZeroExtendU16 => (Family::ZeroExtendU16, 1, extend(0xb7, false)),
            Kind::ZeroExtendU32 => {
                let mut form = Form::new(0x89, left, right);
                form.wide = false;
                (Family::ZeroExtendU32, 1, form)
            }
            Kind::SignExtendI8 => (Family::SignExtendI8, 1, extend(0xbe, true)),
            Kind::SignExtendI16 => (Family::SignExtendI16, 1, extend(0xbf, true)),
            Kind::SignExtendI32 => (Family::SignExtendI32, 1, extend(0x63, true)),
            Kind::SelectI64 { condition } => {
                let code = condition_code(condition);
                let mut form = if result == left {
                    Form::new(0x40 | (code ^ 1), result, right)
                } else {
                    Form::new(0x40 | code, result, left).with_copy(right, result)
                };
                form.escape = true;
                (Family::SelectI64, 4, form)
            }
            Kind::LoadIndexed { .. }
            | Kind::StoreIndexed { .. }
            | Kind::Load8Indexed
            | Kind::Load16Indexed
            | Kind::Load32Indexed
            | Kind::Load64Indexed => {
                let Some(access) = kind.indexed_memory() else {
                    return Ok(false);
                };
                let Some(resolved) = address else {
                    return Ok(false);
                };
                if resolved.displacement != i64::from(access.byte_offset) {
                    return Ok(false);
                }
                let store = access.is_store();
                let size = access.byte_size;
                let opcode = match (store, access.signed, size) {
                    (true, false, 1) => 0x88,
                    (true, false, 2 | 4 | 8) => 0x89,
                    (false, true, 1) => 0xbe,
                    (false, true, 2) => 0xbf,
                    (false, true, 4) => 0x63,
                    (false, false, 1) => 0xb6,
                    (false, false, 2) => 0xb7,
                    (false, false, 4 | 8) => 0x8b,
                    _ => return Ok(false),
                };
                let mut form = Form::new(opcode, result, left);
                form.wide = access.signed || size == 8;
                form.word = store && size == 2;
                form.force_rex = store && size == 1 && result >= 4;
                form.escape = !store && size <= 2;
                form.sib = true;
                form.index = right;
                form.scale = access.scale.trailing_zeros() as u8;
                form.displacement(access.byte_offset, true);
                (
                    access.family,
                    if store {
                        9
                    } else {
                        5 + size.trailing_zeros() as usize
                    },
                    form,
                )
            }
            _ => return Ok(false),
        };
        if key.family != family || operands.len() != if matches!(shape, 1 | 3) { 2 } else { 3 } {
            return Ok(false);
        }
        encoding_admission::admit_address(kind, address.map(|resolved| resolved.symbolic))?;
        let views = row_encoding::InlineViews::from_machine(machine);
        let views = views.as_slice();
        let slot = &mut self.variable.effects[shape];
        if slot.is_none() {
            let scratch = &mut self.x86_64_scratch;
            if let Some(resolved) = address {
                isa_x86_64::encode_x86_64_selected_memory_form_into(
                    physical,
                    kind,
                    key,
                    views,
                    resolved.displacement,
                    scratch,
                )
            } else {
                isa_x86_64::encode_x86_64_selected_form_into(physical, kind, key, views, scratch)
            }
            .map_err(Error::X86_64)?;
            *slot = Some(scratch.encoded().clone());
        }
        let effects = slot.as_ref().ok_or(Error::ArtifactMismatch)?;
        if *effects != machine.alternative.encoded {
            return Err(if address.is_some() {
                Error::ArtifactMismatch
            } else {
                Error::ImplicitFootprintMismatch(selected.id)
            });
        }
        let (reads, writes) = views.split_at(effects.external_operand_reads.len());
        let handle = self.encoded.intern_footprint_parts(reads, writes, effects);
        self.enqueue_form(
            selected.id,
            machine,
            form,
            handle,
            SelectedFormEncodingState::Encoded,
            address,
        )?;
        Ok(true)
    }
    fn enqueue_form(
        &mut self,
        instruction: SelectedInstructionId,
        machine: &PostAllocationMachineInstruction<'_>,
        form: Form,
        handle: SelectedFormDecodedFootprintHandle,
        state: SelectedFormEncodingState,
        address: Option<ResolvedPhysicalAddress>,
    ) -> Result<(), Error> {
        let row = self.push_pending_row(instruction, machine.alternative.key, state, address)?;
        self.rows[row as usize].footprint = handle;
        let tile = &mut self.variable;
        let lane = tile.len;
        tile.forms[lane] = form;
        tile.rows[lane] = row;
        (tile.minimum[lane], tile.maximum[lane]) = size_bounds(machine.alternative.size);
        tile.len += 1;
        if tile.len == LANES {
            tile.flush(&mut self.rows, &mut self.encoded)?;
        }
        Ok(())
    }
}
