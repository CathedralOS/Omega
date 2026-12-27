use super::*;
use crate::isa_alpha::{bind, encoding::Tape};
use allocation::ScalarHome;
use calling_conventions::{IndirectPointerLocation, ValueLocation};
use register_environment::validated_alpha_physical_register_model;
use semantic_vocabulary::IntegerSign;

fn selector<'a>() -> Selector<'a> {
    Selector {
        machine: MachineId::new(1).unwrap(),
        resolver: None,
        native_geometry: None,
        result_passing: AlphaResultPassing::NoneOrZeroSized,
        sret_slot: None,
        places: vec![],
        call_descriptor_base: 0,
        call_descriptor_count: 0,
        call_copy_base: 0,
        call_copy_words: 0,
        owned_binding_scratch_base: 0,
        owned_binding_scratch_words: 0,
        record_fields: vec![],
        sum_cases: vec![],
        values: Vec::new(),
        code: vec![],
        next_label: 0,
        descriptors: &[],
        known_constants: &[],
        indirect_targets: vec![],
        uses_indirect_dispatch: false,
    }
}

impl Selector<'_> {
    fn place_meta_mut(&mut self, place: PlaceId) -> &mut PlaceMeta {
        match self
            .places
            .binary_search_by_key(&place, |entry| entry.place)
        {
            Ok(index) => &mut self.places[index],
            Err(index) => {
                self.places.insert(
                    index,
                    PlaceMeta {
                        place,
                        slot: None,
                        structural_type: None,
                        param_pointer: false,
                        readonly_param: false,
                        scalar_ref_descriptor: false,
                        primitive_scalar: None,
                        block_param: None,
                        array_local: None,
                        structural_array: None,
                        element_view: None,
                        byte_local: None,
                    },
                );
                &mut self.places[index]
            }
        }
    }

    fn value_meta_mut(&mut self, id: ValueId) -> &mut ValueMeta {
        match self.values.binary_search_by_key(&id, |entry| entry.id) {
            Ok(index) => &mut self.values[index],
            Err(index) => {
                self.values.insert(
                    index,
                    ValueMeta {
                        id,
                        scalar_type: None,
                        wide_slot: None,
                    },
                );
                &mut self.values[index]
            }
        }
    }

    fn set_locals(&mut self, rows: impl IntoIterator<Item = (PlaceId, usize)>) {
        for entry in &mut self.places {
            entry.slot = None;
        }
        for (place, slot) in rows {
            self.place_meta_mut(place).slot = Some(slot);
        }
    }

    fn set_param_pointers(&mut self, places: impl IntoIterator<Item = PlaceId>) {
        for entry in &mut self.places {
            entry.param_pointer = false;
        }
        for place in places {
            self.place_meta_mut(place).param_pointer = true;
        }
    }

    fn set_readonly_param_places(&mut self, places: impl IntoIterator<Item = PlaceId>) {
        for entry in &mut self.places {
            entry.readonly_param = false;
        }
        for place in places {
            self.place_meta_mut(place).readonly_param = true;
        }
    }

    fn set_scalar_ref_descriptors(&mut self, places: impl IntoIterator<Item = PlaceId>) {
        for entry in &mut self.places {
            entry.scalar_ref_descriptor = false;
        }
        for place in places {
            self.place_meta_mut(place).scalar_ref_descriptor = true;
        }
    }

    #[allow(dead_code)]
    fn set_primitive_locals(
        &mut self,
        rows: impl IntoIterator<Item = (PlaceId, ClosedScalarType)>,
    ) {
        for entry in &mut self.places {
            entry.primitive_scalar = None;
        }
        for (place, scalar) in rows {
            self.place_meta_mut(place).primitive_scalar = Some(scalar);
        }
    }

    fn set_block_structural_params(
        &mut self,
        rows: impl IntoIterator<Item = (PlaceId, BlockParamKind)>,
    ) {
        for entry in &mut self.places {
            entry.block_param = None;
        }
        for (place, kind) in rows {
            self.place_meta_mut(place).block_param = Some(kind);
        }
    }

    fn set_place_types(&mut self, rows: impl IntoIterator<Item = (PlaceId, StructuralTypeId)>) {
        for entry in &mut self.places {
            entry.structural_type = None;
        }
        for (place, ty) in rows {
            self.place_meta_mut(place).structural_type = Some(ty);
        }
    }

    fn set_array_locals(&mut self, rows: impl IntoIterator<Item = (PlaceId, ScalarArrayStorage)>) {
        for entry in &mut self.places {
            entry.array_local = None;
        }
        for (place, storage) in rows {
            self.place_meta_mut(place).array_local = Some(storage);
        }
    }

    fn set_structural_arrays(
        &mut self,
        rows: impl IntoIterator<Item = (PlaceId, StructuralArrayLayout)>,
    ) {
        for entry in &mut self.places {
            entry.structural_array = None;
        }
        for (place, layout) in rows {
            self.place_meta_mut(place).structural_array = Some(layout);
        }
    }

    fn set_element_views(&mut self, rows: impl IntoIterator<Item = (PlaceId, LocalElementView)>) {
        for entry in &mut self.places {
            entry.element_view = None;
        }
        for (place, view) in rows {
            self.place_meta_mut(place).element_view = Some(view);
        }
    }

    fn set_byte_locals(&mut self, rows: impl IntoIterator<Item = (PlaceId, LocalByteSequence)>) {
        for entry in &mut self.places {
            entry.byte_local = None;
        }
        for (place, byte_local) in rows {
            self.place_meta_mut(place).byte_local = Some(byte_local);
        }
    }

    fn set_value_types(&mut self, rows: impl IntoIterator<Item = (ValueId, ClosedScalarType)>) {
        for entry in &mut self.values {
            entry.scalar_type = None;
        }
        for (id, ty) in rows {
            self.value_meta_mut(id).scalar_type = Some(ty);
        }
    }

    fn set_wide_values(&mut self, rows: impl IntoIterator<Item = (ValueId, usize)>) {
        for entry in &mut self.values {
            entry.wide_slot = None;
        }
        for (id, slot) in rows {
            self.value_meta_mut(id).wide_slot = Some(slot);
        }
    }
}

fn eval_selected(code: &[Instruction], inputs: &[(ValueId, u64)], out: ValueId) -> Result<u64, ()> {
    eval_selected_with_locals(code, inputs, out, 0)
}

fn eval_selected_with_locals(
    code: &[Instruction],
    inputs: &[(ValueId, u64)],
    out: ValueId,
    local_words: usize,
) -> Result<u64, ()> {
    eval_selected_with_locals_and_output(code, inputs, out, local_words).map(|(val, _)| val)
}

fn eval_selected_with_locals_and_output(
    code: &[Instruction],
    inputs: &[(ValueId, u64)],
    out: ValueId,
    local_words: usize,
) -> Result<(u64, Vec<u8>), ()> {
    let model = validated_alpha_physical_register_model().model();
    let frame = allocation::plan_scalar_frame(local_words, 0, &[]).unwrap();
    let mut homes: Vec<(ValueId, ScalarHome)> = inputs
        .iter()
        .enumerate()
        .map(|(i, &(id, _))| {
            let reg = 16 + i;
            (id, ScalarHome::Register(model.views[reg].id))
        })
        .collect();
    if !homes.iter().any(|(id, _)| *id == out) {
        let reg = 16 + homes.len();
        homes.push((out, ScalarHome::Register(model.views[reg].id)));
    }
    homes.sort_by_key(|(id, _)| *id);

    let mut full = Vec::with_capacity(code.len() + inputs.len() + 3);
    if frame.size_bytes != 0 {
        full.push(Instruction::EnterFrame);
    }
    for &(id, value) in inputs {
        full.push(Instruction::Imm(Value(id), value));
    }
    full.extend_from_slice(code);
    full.push(Instruction::Mov(RESULT, Value(out)));
    full.push(Instruction::Halt(RESULT));
    let used_helpers = super::super::collect_used_helpers(&full);
    if used_helpers != 0 {
        full.extend(super::super::runtime_helpers_code(used_helpers));
    }

    let bound = bind(&full, &homes, &frame).unwrap();
    let mut tape = Tape::default();
    tape.append(&bound).unwrap();
    let bytes = tape.finish().unwrap();
    eval_alpha_tape(&bytes)
}

#[test]
fn returned_literal_survives_reuse_of_the_callee_frame() {
    let first = Label::Function(MachineId::new(1).unwrap());
    let second = Label::Function(MachineId::new(2).unwrap());
    let saved = Fixed(16);
    let slot = PlaceId::new(1).unwrap();
    let expected = b"first\0literal crossing a chunk";
    let mut code = vec![
        Instruction::Call(first),
        Instruction::Mov(saved, RESULT),
        Instruction::Call(second),
        Instruction::Imm(Fixed(17), 1),
    ];
    for _ in expected {
        code.extend([
            Instruction::LoadByte(RIGHT_SCRATCH, saved),
            Instruction::Write(RIGHT_SCRATCH),
            Instruction::Add(saved, Fixed(17)),
        ]);
    }
    code.extend([
        Instruction::LoadByte(RESULT, RESULT),
        Instruction::Halt(RESULT),
    ]);
    for (label, bytes) in [(first, expected.as_slice()), (second, b"other")] {
        let mut sel = selector();
        sel.set_locals([(slot, 0)]);
        sel.set_byte_locals([(slot, LocalByteSequence::ViewSlot { writable: false })]);
        sel.code
            .extend([Instruction::Label(label), Instruction::EnterFrame]);
        sel.establish_byte_sequence_literal(slot, bytes).unwrap();
        sel.byte_sequence_backing_ptr(slot, RESULT).unwrap();
        sel.code
            .extend([Instruction::LeaveFrame, Instruction::Return]);
        code.extend(sel.code);
    }
    let frame = allocation::plan_scalar_frame(2, 0, &[]).unwrap();
    let bound = bind(&code, &[], &frame).unwrap();
    let (startup, compact) = Tape::compact_code(bound.clone());
    for (init, body) in [(vec![], bound), (startup, compact)] {
        let mut tape = Tape::default();
        tape.append(&init).unwrap();
        tape.append(&body).unwrap();
        let (result, output) = eval_alpha_tape(&tape.finish().unwrap()).unwrap();
        assert_eq!(output, expected);
        assert_eq!(result, u64::from(b'o'));
    }
}

const TEST_FRAME: usize = 65536;

fn eval_alpha_tape(bytes: &[u8]) -> Result<(u64, Vec<u8>), ()> {
    let mut mem = vec![0u8; TEST_FRAME + 4096];
    mem[..bytes.len()].copy_from_slice(bytes);
    let mut regs = [0u64; 256];
    let mut return_stack = Vec::new();
    let mut stdout = Vec::new();
    regs[1] = TEST_FRAME as u64;
    regs[2] = WORD_BYTES; // STRIDE constant register
    let mut pc = 0usize;
    let mut steps = 0usize;
    while pc < bytes.len() {
        steps += 1;
        assert!(steps < 100_000, "Alpha test tape exceeded step limit");
        match bytes[pc] {
            0x00 => return Ok((regs[usize::from(bytes[pc + 1])], stdout)),
            0x01 => {
                let dst = usize::from(bytes[pc + 1]);
                let val = u64::from_le_bytes(bytes[pc + 2..pc + 10].try_into().unwrap());
                regs[dst] = val;
                pc += 10;
            }
            0x02 => {
                regs[usize::from(bytes[pc + 1])] = regs[usize::from(bytes[pc + 2])];
                pc += 3;
            }
            0x03 => {
                let d = usize::from(bytes[pc + 1]);
                let s = usize::from(bytes[pc + 2]);
                regs[d] = regs[d].wrapping_add(regs[s]);
                pc += 3;
            }
            0x04 => {
                let d = usize::from(bytes[pc + 1]);
                let s = usize::from(bytes[pc + 2]);
                regs[d] = regs[d].wrapping_sub(regs[s]);
                pc += 3;
            }
            0x05 => {
                let d = usize::from(bytes[pc + 1]);
                let s = usize::from(bytes[pc + 2]);
                regs[d] = regs[d].wrapping_mul(regs[s]);
                pc += 3;
            }
            0x06 => {
                let d = usize::from(bytes[pc + 1]);
                let s = usize::from(bytes[pc + 2]);
                let a = regs[d] as i64;
                let b = regs[s] as i64;
                if b == 0 || (a == i64::MIN && b == -1) {
                    return Err(());
                }
                regs[d] = (a / b) as u64;
                pc += 3;
            }
            0x07 => {
                let d = usize::from(bytes[pc + 1]);
                let s = usize::from(bytes[pc + 2]);
                let a = regs[d] as i64;
                let b = regs[s] as i64;
                if b == 0 || (a == i64::MIN && b == -1) {
                    return Err(());
                }
                regs[d] = (a % b) as u64;
                pc += 3;
            }
            0x08 => {
                let d = usize::from(bytes[pc + 1]);
                let a = regs[usize::from(bytes[pc + 2])] as usize;
                if a >= mem.len() {
                    return Err(());
                }
                regs[d] = u64::from(mem[a]);
                pc += 3;
            }
            0x09 => {
                let a = regs[usize::from(bytes[pc + 1])] as usize;
                let s = regs[usize::from(bytes[pc + 2])];
                if a >= mem.len() {
                    return Err(());
                }
                mem[a] = (s & 0xff) as u8;
                pc += 3;
            }
            0x0a => {
                let d = usize::from(bytes[pc + 1]);
                let a = regs[usize::from(bytes[pc + 2])] as usize;
                if a + 8 > mem.len() {
                    return Err(());
                }
                regs[d] = u64::from_le_bytes(mem[a..a + 8].try_into().unwrap());
                pc += 3;
            }
            0x0b => {
                let a = regs[usize::from(bytes[pc + 1])] as usize;
                let s = regs[usize::from(bytes[pc + 2])];
                if a + 8 > mem.len() {
                    return Err(());
                }
                mem[a..a + 8].copy_from_slice(&s.to_le_bytes());
                pc += 3;
            }
            0x0c => {
                pc = u64::from_le_bytes(bytes[pc + 1..pc + 9].try_into().unwrap()) as usize;
            }
            0x0d => {
                let cond = regs[usize::from(bytes[pc + 1])];
                let target =
                    u64::from_le_bytes(bytes[pc + 2..pc + 10].try_into().unwrap()) as usize;
                pc = if cond == 0 { target } else { pc + 10 };
            }
            0x0f => {
                let a = regs[usize::from(bytes[pc + 1])] as i64;
                let b = regs[usize::from(bytes[pc + 2])] as i64;
                let target =
                    u64::from_le_bytes(bytes[pc + 3..pc + 11].try_into().unwrap()) as usize;
                pc = if a < b { target } else { pc + 11 };
            }
            0x10 => {
                let a = regs[usize::from(bytes[pc + 1])];
                let b = regs[usize::from(bytes[pc + 2])];
                let target =
                    u64::from_le_bytes(bytes[pc + 3..pc + 11].try_into().unwrap()) as usize;
                pc = if a == b { target } else { pc + 11 };
            }
            0x12 => {
                stdout.push((regs[usize::from(bytes[pc + 1])] & 0xff) as u8);
                pc += 2;
            }
            0x13 => {
                let target = u64::from_le_bytes(bytes[pc + 1..pc + 9].try_into().unwrap()) as usize;
                return_stack.push(pc + 9);
                pc = target;
            }
            0x14 => {
                pc = return_stack.pop().ok_or(())?;
            }
            0xff => return Err(()),
            opcode => panic!("unexpected opcode {opcode:#x} at pc {pc}"),
        }
    }
    Err(())
}

#[test]
fn swapped_arguments_are_staged_before_touching_parameter_registers() {
    let mut selected = selector();
    let first = ValueId::new(1).unwrap();
    let second = ValueId::new(2).unwrap();
    selected
        .parallel_copy(
            [
                Ok((Fixed(16), Value(second))),
                Ok((Fixed(17), Value(first))),
            ]
            .into_iter(),
        )
        .unwrap();
    assert_eq!(
        selected.code,
        [
            Instruction::Mov(Fixed(128), Value(second)),
            Instruction::Mov(Fixed(129), Value(first)),
            Instruction::Mov(Fixed(16), Fixed(128)),
            Instruction::Mov(Fixed(17), Fixed(129)),
        ]
    );
}

#[test]
fn signed_word_remainder_by_minus_one_bypasses_the_alpha_overflow_trap() {
    let integer = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let divisor = ValueId::new(2).unwrap();
    let mut selected = selector();
    selected
        .arithmetic(
            Operator::Remainder,
            false,
            integer,
            ValueId::new(3).unwrap(),
            ValueId::new(1).unwrap(),
            divisor,
        )
        .unwrap();
    assert!(selected.code.windows(7).any(|sequence| matches!(sequence, [
        Instruction::Imm(flag, u64::MAX),
        Instruction::JumpEqual(Value(input), compare, special),
        Instruction::Mod(result, Value(operand)),
        Instruction::Jump(done),
        Instruction::Label(minus_one),
        Instruction::Imm(zero, 0),
        Instruction::Label(exit),
    ] if flag == compare && *input == divisor && input == operand
        && special == minus_one && result == zero && done == exit)));
}

#[test]
fn unsigned_64_bit_division_and_remainder_execute_all_boundary_regimes() {
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let left = ValueId::new(1).unwrap();
    let right = ValueId::new(2).unwrap();
    let out = ValueId::new(3).unwrap();

    for (n, d) in [
        (0u64, 1u64),
        (100, 7),
        (u64::MAX, 1),
        (u64::MAX, 2),
        (u64::MAX, 3),
        (u64::MAX, (1u64 << 63) - 1),
        (u64::MAX, 1u64 << 63),
        (u64::MAX, u64::MAX),
        (1u64 << 63, 2),
        (1u64 << 63, (1u64 << 63) - 1),
        (1u64 << 63, 1u64 << 63),
        (1u64 << 63, u64::MAX),
        ((1u64 << 63) - 1, 1u64 << 63),
        (u64::MAX - 1, (1u64 << 63) - 1),
        (0xdead_beef_cafe_babe, 0x1234_5678_9abc),
    ] {
        let mut div_sel = selector();
        div_sel
            .arithmetic(Operator::Divide, true, u64_ty, out, left, right)
            .unwrap();
        assert_eq!(
            eval_selected(&div_sel.code, &[(left, n), (right, d)], out),
            Ok(n / d),
            "u64 div {n} / {d}"
        );

        let mut rem_sel = selector();
        rem_sel
            .arithmetic(Operator::Remainder, true, u64_ty, out, left, right)
            .unwrap();
        assert_eq!(
            eval_selected(&rem_sel.code, &[(left, n), (right, d)], out),
            Ok(n % d),
            "u64 rem {n} % {d}"
        );
    }
    // Zero divisor fails closed with Trap.
    let mut div_zero = selector();
    div_zero
        .arithmetic(Operator::Divide, true, u64_ty, out, left, right)
        .unwrap();
    assert_eq!(
        eval_selected(&div_zero.code, &[(left, 42), (right, 0)], out),
        Err(())
    );
}

#[test]
fn wrapping_63_bit_arithmetic_avoids_signed_min_modulus() {
    let u63_ty = IntegerType::new(IntegerSign::Unsigned, 63).unwrap();
    let i63_ty = IntegerType::new(IntegerSign::Signed, 63).unwrap();
    let left = ValueId::new(1).unwrap();
    let right = ValueId::new(2).unwrap();
    let out = ValueId::new(3).unwrap();

    let mut u_add = selector();
    u_add
        .arithmetic(Operator::Add, true, u63_ty, out, left, right)
        .unwrap();
    let u63_max = (1u64 << 63) - 1;
    assert_eq!(
        eval_selected(&u_add.code, &[(left, u63_max), (right, 1)], out),
        Ok(0)
    );
    assert_eq!(
        eval_selected(&u_add.code, &[(left, u63_max), (right, 5)], out),
        Ok(4)
    );

    let mut s_add = selector();
    s_add
        .arithmetic(Operator::Add, true, i63_ty, out, left, right)
        .unwrap();
    let i63_max = ((1i64 << 62) - 1) as u64;
    let i63_min = (-(1i64 << 62)) as u64;
    assert_eq!(
        eval_selected(&s_add.code, &[(left, i63_max), (right, 1)], out),
        Ok(i63_min)
    );
    assert_eq!(
        eval_selected(
            &s_add.code,
            &[(left, i63_min), (right, (-1i64) as u64)],
            out
        ),
        Ok(i63_max)
    );
}

#[test]
fn bitwise_operations_match_two_complement_semantics_across_widths() {
    let left = ValueId::new(1).unwrap();
    let right = ValueId::new(2).unwrap();
    let out = ValueId::new(3).unwrap();
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();

    let a = 0xf012_3456_789a_bcdeu64;
    let b = 0x89ab_cdef_0123_4567u64;
    for (a, b) in [
        (a, b),
        (0, u64::MAX),
        (u64::MAX, u64::MAX),
        (1 << 63, 1 << 63),
        (u64::MAX, 1),
        (1 << 63, (1 << 63) - 1),
    ] {
        for (op, expected) in [
            (integer::BitwiseOp::And, a & b),
            (integer::BitwiseOp::Or, a | b),
            (integer::BitwiseOp::Xor, a ^ b),
        ] {
            let mut sel = selector();
            sel.bitwise(op, u64_ty, out, left, right).unwrap();
            assert_eq!(
                eval_selected(&sel.code, &[(left, a), (right, b)], out),
                Ok(expected)
            );
        }
    }

    // Bitwise NOT across u64, u8, and i8.
    let mut not_u64 = selector();
    not_u64.bitwise_not(u64_ty, out, left).unwrap();
    assert_eq!(eval_selected(&not_u64.code, &[(left, a)], out), Ok(!a));

    let mut not_u8 = selector();
    not_u8.bitwise_not(u8_ty, out, left).unwrap();
    assert_eq!(eval_selected(&not_u8.code, &[(left, 0x0f)], out), Ok(0xf0));

    let mut not_i8 = selector();
    not_i8.bitwise_not(i8_ty, out, left).unwrap();
    assert_eq!(
        eval_selected(&not_i8.code, &[(left, (-128i64) as u64)], out),
        Ok(127)
    );
    assert_eq!(
        eval_selected(&not_i8.code, &[(left, 0)], out),
        Ok((-1i64) as u64)
    );
}

#[test]
fn shifts_handle_64_bit_signed_unsigned_and_non_power_of_two_wrapping_counts() {
    let val = ValueId::new(1).unwrap();
    let cnt = ValueId::new(2).unwrap();
    let out = ValueId::new(3).unwrap();
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let i64_ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let u24_ty = IntegerType::new(IntegerSign::Unsigned, 24).unwrap();
    let i8_ty = IntegerType::new(IntegerSign::Signed, 8).unwrap();

    // u64 wrapping left & logical right shifts.
    let mut shl = selector();
    shl.shift(false, true, u64_ty, false, out, val, cnt)
        .unwrap();
    assert_eq!(
        eval_selected(&shl.code, &[(val, 1), (cnt, 63)], out),
        Ok(1u64 << 63)
    );
    assert_eq!(
        eval_selected(&shl.code, &[(val, 0x1234), (cnt, 64)], out),
        Ok(0x1234)
    );

    let mut shr_u = selector();
    shr_u
        .shift(true, true, u64_ty, false, out, val, cnt)
        .unwrap();
    assert_eq!(
        eval_selected(&shr_u.code, &[(val, u64::MAX), (cnt, 1)], out),
        Ok(u64::MAX >> 1)
    );
    assert_eq!(
        eval_selected(&shr_u.code, &[(val, 1u64 << 63), (cnt, 63)], out),
        Ok(1)
    );
    assert_eq!(
        eval_selected(&shr_u.code, &[(val, 1u64 << 63), (cnt, 0)], out),
        Ok(1u64 << 63)
    );

    // i64 arithmetic right shift (negative and positive).
    let mut shr_s = selector();
    shr_s
        .shift(true, false, i64_ty, false, out, val, cnt)
        .unwrap();
    assert_eq!(
        eval_selected(&shr_s.code, &[(val, i64::MIN as u64), (cnt, 1)], out),
        Ok((i64::MIN >> 1) as u64)
    );
    assert_eq!(
        eval_selected(&shr_s.code, &[(val, i64::MIN as u64), (cnt, 63)], out),
        Ok((-1i64) as u64)
    );
    assert_eq!(
        eval_selected(&shr_s.code, &[(val, (-3i64) as u64), (cnt, 1)], out),
        Ok((-2i64) as u64)
    );
    assert_eq!(
        eval_selected(&shr_s.code, &[(val, 9), (cnt, 1)], out),
        Ok(4)
    );

    // Non-power-of-two u24 wrapping shift with signed negative & unsigned u64::MAX counts.
    let mut shl_u24_signed_cnt = selector();
    shl_u24_signed_cnt
        .shift(false, true, u24_ty, true, out, val, cnt)
        .unwrap();
    // (-1).rem_euclid(24) == 23 -> 1 << 23 = 0x800000
    assert_eq!(
        eval_selected(
            &shl_u24_signed_cnt.code,
            &[(val, 1), (cnt, (-1i64) as u64)],
            out
        ),
        Ok(1u64 << 23)
    );
    // i64::MIN.rem_euclid(24) == 16 -> 1 << 16 = 0x10000
    assert_eq!(
        eval_selected(
            &shl_u24_signed_cnt.code,
            &[(val, 1), (cnt, i64::MIN as u64)],
            out
        ),
        Ok(1u64 << 16)
    );

    let mut shl_u24_unsigned_cnt = selector();
    shl_u24_unsigned_cnt
        .shift(false, true, u24_ty, false, out, val, cnt)
        .unwrap();
    // u64::MAX % 24 == 15 -> 1 << 15 = 0x8000
    assert_eq!(
        eval_selected(
            &shl_u24_unsigned_cnt.code,
            &[(val, 1), (cnt, u64::MAX)],
            out
        ),
        Ok(1u64 << 15)
    );

    // Narrow signed i8 wrapping left shift wraps to signed range.
    let mut shl_i8 = selector();
    shl_i8
        .shift(false, true, i8_ty, false, out, val, cnt)
        .unwrap();
    assert_eq!(
        eval_selected(&shl_i8.code, &[(val, 1), (cnt, 7)], out),
        Ok((-128i64) as u64)
    );
}

#[test]
fn saturating_arithmetic_executes_all_operators_and_carriers() {
    use legalized_operations::LegalizedSaturatingOperator as Sat;
    use optimization_core::AcceptedObligationFactIdentity;
    use semantic_vocabulary::ObligationId;

    let left = ValueId::new(1).unwrap();
    let right = ValueId::new(2).unwrap();
    let out = ValueId::new(3).unwrap();
    let dummy_div = Sat::Divide {
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_canonical_bytes(b"nz"),
    };
    let dummy_rem = Sat::Remainder {
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_canonical_bytes(b"nz"),
    };

    let run = |op: Sat, signed: bool, bits: u16, a: u64, b: u64| {
        let sign = if signed {
            IntegerSign::Signed
        } else {
            IntegerSign::Unsigned
        };
        let ty = IntegerType::new(sign, bits).unwrap();
        let mut sel = selector();
        sel.saturating_binary(op, ty, out, left, right).unwrap();
        eval_selected(&sel.code, &[(left, a), (right, b)], out).unwrap()
    };

    // Narrow u8 & i8
    assert_eq!(run(Sat::Add, false, 8, 250, 20), 255);
    assert_eq!(run(Sat::Subtract, false, 8, 5, 20), 0);
    assert_eq!(run(Sat::Multiply, false, 8, 20, 20), 255);
    assert_eq!(run(Sat::Add, true, 8, 120, 20), 127);
    assert_eq!(
        run(Sat::Subtract, true, 8, (-120i64) as u64, 20),
        (-128i64) as u64
    );
    assert_eq!(
        run(Sat::Multiply, true, 8, (-128i64) as u64, (-1i64) as u64),
        127
    );
    assert_eq!(
        run(dummy_div, true, 8, (-128i64) as u64, (-1i64) as u64),
        127
    );
    assert_eq!(run(dummy_rem, true, 8, (-128i64) as u64, (-1i64) as u64), 0);

    // u32 (uses wide mul_wide_checked) & i32 (fits in signed i64)
    assert_eq!(
        run(Sat::Multiply, false, 32, 100_000, 100_000),
        u64::from(u32::MAX)
    );
    assert_eq!(
        run(Sat::Multiply, false, 32, 65_535, 65_535),
        65_535 * 65_535
    );
    assert_eq!(
        run(
            Sat::Multiply,
            true,
            32,
            i64::from(i32::MIN) as u64,
            (-1i64) as u64
        ),
        i64::from(i32::MAX) as u64
    );

    // u63 & i63
    let u63_max = (1u64 << 63) - 1;
    assert_eq!(run(Sat::Add, false, 63, u63_max, 1), u63_max);
    assert_eq!(run(Sat::Add, false, 63, u63_max - 5, 3), u63_max - 2);
    assert_eq!(run(Sat::Subtract, false, 63, 3, 10), 0);
    assert_eq!(run(Sat::Subtract, false, 63, 10, 3), 7);
    assert_eq!(
        run(Sat::Multiply, false, 63, 1u64 << 32, 1u64 << 32),
        u63_max
    );
    let i63_max = ((1i64 << 62) - 1) as u64;
    let i63_min = (-(1i64 << 62)) as u64;
    assert_eq!(run(Sat::Add, true, 63, i63_max, 1), i63_max);
    assert_eq!(run(Sat::Subtract, true, 63, i63_min, 1), i63_min);
    assert_eq!(
        run(Sat::Multiply, true, 63, i63_min, (-1i64) as u64),
        i63_max
    );

    // u64
    assert_eq!(run(Sat::Add, false, 64, u64::MAX, 1), u64::MAX);
    assert_eq!(run(Sat::Add, false, 64, u64::MAX - 5, 5), u64::MAX);
    assert_eq!(run(Sat::Subtract, false, 64, 10, 20), 0);
    assert_eq!(run(Sat::Subtract, false, 64, u64::MAX, 1), u64::MAX - 1);
    assert_eq!(run(Sat::Multiply, false, 64, u64::MAX, 1), u64::MAX);
    assert_eq!(run(Sat::Multiply, false, 64, u64::MAX, 2), u64::MAX);
    assert_eq!(run(Sat::Multiply, false, 64, u64::MAX, 0), 0);
    assert_eq!(
        run(Sat::Multiply, false, 64, 1u64 << 32, 1u64 << 32),
        u64::MAX
    );
    assert_eq!(run(dummy_div, false, 64, u64::MAX, 2), u64::MAX / 2);
    assert_eq!(run(dummy_rem, false, 64, u64::MAX, 3), 0);

    // i64
    assert_eq!(run(Sat::Add, true, 64, i64::MAX as u64, 1), i64::MAX as u64);
    assert_eq!(
        run(Sat::Add, true, 64, i64::MIN as u64, (-1i64) as u64),
        i64::MIN as u64
    );
    assert_eq!(run(Sat::Add, true, 64, 0, i64::MIN as u64), i64::MIN as u64);
    assert_eq!(
        run(Sat::Subtract, true, 64, i64::MIN as u64, 1),
        i64::MIN as u64
    );
    assert_eq!(
        run(Sat::Subtract, true, 64, 0, i64::MIN as u64),
        i64::MAX as u64
    );
    assert_eq!(
        run(Sat::Subtract, true, 64, (-1i64) as u64, i64::MIN as u64),
        i64::MAX as u64
    );
    assert_eq!(
        run(Sat::Multiply, true, 64, i64::MIN as u64, (-1i64) as u64),
        i64::MAX as u64
    );
    assert_eq!(
        run(Sat::Multiply, true, 64, i64::MIN as u64, 1),
        i64::MIN as u64
    );
    assert_eq!(run(Sat::Multiply, true, 64, i64::MIN as u64, 0), 0);
    assert_eq!(
        run(
            Sat::Multiply,
            true,
            64,
            (-(1i64 << 32)) as u64,
            (-(1i64 << 31)) as u64
        ),
        i64::MAX as u64
    );
    assert_eq!(
        run(
            Sat::Multiply,
            true,
            64,
            (-(1i64 << 32)) as u64,
            (1i64 << 31) as u64
        ),
        i64::MIN as u64
    );
    assert_eq!(
        run(dummy_div, true, 64, i64::MIN as u64, (-1i64) as u64),
        i64::MAX as u64
    );
    assert_eq!(run(dummy_div, true, 64, (-7i64) as u64, (-1i64) as u64), 7);
    assert_eq!(run(dummy_rem, true, 64, i64::MIN as u64, (-1i64) as u64), 0);
}

#[test]
fn trapping_operations_execute_and_trap_across_all_forms() {
    use target_vocabulary::{SaturatingCarrier as C, TrappingForm, TrappingOperation as Op};

    let left = ValueId::new(1).unwrap();
    let right = ValueId::new(2).unwrap();
    let out = ValueId::new(3).unwrap();

    let run_bin = |op: Op, carrier: C, a: u64, b: u64| {
        let mut sel = selector();
        sel.trapping_binary(
            TrappingForm {
                operation: op,
                carrier,
            },
            out,
            left,
            right,
        )
        .unwrap();
        eval_selected(&sel.code, &[(left, a), (right, b)], out)
    };
    let run_conv = |source: C, target: C, a: u64| {
        let mut sel = selector();
        sel.trapping_convert(
            TrappingForm {
                operation: Op::Convert {
                    source: source.sign(),
                },
                carrier: target,
            },
            source,
            out,
            left,
        )
        .unwrap();
        eval_selected(&sel.code, &[(left, a)], out)
    };

    // Add / Sub / Mul (narrow + 64-bit)
    assert_eq!(run_bin(Op::Add, C::I8, 100, 27), Ok(127));
    assert_eq!(run_bin(Op::Add, C::I8, 100, 28), Err(()));
    assert_eq!(run_bin(Op::Subtract, C::U8, 5, 5), Ok(0));
    assert_eq!(run_bin(Op::Subtract, C::U8, 5, 6), Err(()));
    assert_eq!(run_bin(Op::Add, C::U64, u64::MAX - 1, 1), Ok(u64::MAX));
    assert_eq!(run_bin(Op::Add, C::U64, u64::MAX, 1), Err(()));
    assert_eq!(run_bin(Op::Subtract, C::U64, 0, 1), Err(()));
    assert_eq!(run_bin(Op::Add, C::I64, i64::MAX as u64, 1), Err(()));
    assert_eq!(run_bin(Op::Subtract, C::I64, i64::MIN as u64, 1), Err(()));
    assert_eq!(
        run_bin(Op::Multiply, C::U32, 65_535, 65_535),
        Ok(65_535 * 65_535)
    );
    assert_eq!(run_bin(Op::Multiply, C::U32, 65_536, 65_536), Err(()));
    assert_eq!(
        run_bin(Op::Multiply, C::I64, i64::MIN as u64, 1),
        Ok(i64::MIN as u64)
    );
    assert_eq!(
        run_bin(Op::Multiply, C::I64, i64::MIN as u64, (-1i64) as u64),
        Err(())
    );
    assert_eq!(run_bin(Op::Multiply, C::U64, u64::MAX, 2), Err(()));

    // Div / Rem (zero divisor and signed MIN / -1 & MIN % -1 trap)
    assert_eq!(run_bin(Op::Divide, C::U64, u64::MAX, 3), Ok(u64::MAX / 3));
    assert_eq!(run_bin(Op::Divide, C::U64, 42, 0), Err(()));
    assert_eq!(run_bin(Op::Remainder, C::U64, 42, 0), Err(()));
    assert_eq!(
        run_bin(Op::Divide, C::I8, (-128i64) as u64, (-1i64) as u64),
        Err(())
    );
    assert_eq!(
        run_bin(Op::Remainder, C::I8, (-128i64) as u64, (-1i64) as u64),
        Err(())
    );
    assert_eq!(
        run_bin(Op::Divide, C::I64, i64::MIN as u64, (-1i64) as u64),
        Err(())
    );
    assert_eq!(
        run_bin(Op::Remainder, C::I64, i64::MIN as u64, (-1i64) as u64),
        Err(())
    );
    assert_eq!(
        run_bin(Op::Remainder, C::I64, (-7i64) as u64, (-1i64) as u64),
        Ok(0)
    );

    // ShiftLeft / ShiftRight (count bounds + ShiftLeft overflow round-trip)
    assert_eq!(run_bin(Op::ShiftLeft, C::U8, 1, 7), Ok(128));
    assert_eq!(run_bin(Op::ShiftLeft, C::U8, 2, 7), Err(()));
    assert_eq!(run_bin(Op::ShiftLeft, C::U8, 1, 8), Err(()));
    assert_eq!(run_bin(Op::ShiftLeft, C::U8, 1, (-1i64) as u64), Err(()));
    assert_eq!(
        run_bin(Op::ShiftLeft, C::I8, (-1i64) as u64, 7),
        Ok((-128i64) as u64)
    );
    assert_eq!(run_bin(Op::ShiftLeft, C::I8, 1, 7), Err(()));
    assert_eq!(run_bin(Op::ShiftLeft, C::U64, 1, 63), Ok(1u64 << 63));
    assert_eq!(run_bin(Op::ShiftLeft, C::U64, 2, 63), Err(()));
    assert_eq!(
        run_bin(Op::ShiftLeft, C::I64, (-1i64) as u64, 63),
        Ok(i64::MIN as u64)
    );
    assert_eq!(run_bin(Op::ShiftLeft, C::I64, 1, 63), Err(()));
    assert_eq!(run_bin(Op::ShiftRight, C::U64, 1u64 << 63, 63), Ok(1));
    assert_eq!(run_bin(Op::ShiftRight, C::U64, 1, 64), Err(()));
    assert_eq!(
        run_bin(Op::ShiftRight, C::I64, i64::MIN as u64, 63),
        Ok((-1i64) as u64)
    );

    // Convert (signed <-> unsigned, narrow <-> wide)
    assert_eq!(run_conv(C::I64, C::U8, 255), Ok(255));
    assert_eq!(run_conv(C::I64, C::U8, 256), Err(()));
    assert_eq!(run_conv(C::I64, C::U8, (-1i64) as u64), Err(()));
    assert_eq!(
        run_conv(C::I64, C::U64, i64::MAX as u64),
        Ok(i64::MAX as u64)
    );
    assert_eq!(run_conv(C::I64, C::U64, (-1i64) as u64), Err(()));
    assert_eq!(
        run_conv(C::U64, C::I64, i64::MAX as u64),
        Ok(i64::MAX as u64)
    );
    assert_eq!(run_conv(C::U64, C::I64, 1u64 << 63), Err(()));
    assert_eq!(run_conv(C::U64, C::I8, 127), Ok(127));
    assert_eq!(run_conv(C::U64, C::I8, 128), Err(()));
    assert_eq!(
        run_conv(C::I64, C::I8, (-128i64) as u64),
        Ok((-128i64) as u64)
    );
    assert_eq!(run_conv(C::I64, C::I8, (-129i64) as u64), Err(()));
}

#[test]
fn bit_operations_execute_clz_ctz_and_bswap() {
    use semantic_vocabulary::ScalarBitOperation as BitOp;

    let input = ValueId::new(1).unwrap();
    let out = ValueId::new(2).unwrap();

    let run = |op: BitOp, bits: u16, x: u64| {
        let ty = IntegerType::new(IntegerSign::Unsigned, bits).unwrap();
        let mut sel = selector();
        sel.bit_op(op, ty, out, input).unwrap();
        eval_selected(&sel.code, &[(input, x)], out).unwrap()
    };

    // LeadingZeros across u8, u32, u64
    assert_eq!(run(BitOp::LeadingZeros, 8, 0), 8);
    assert_eq!(run(BitOp::LeadingZeros, 8, 1), 7);
    assert_eq!(run(BitOp::LeadingZeros, 8, 0x80), 0);
    assert_eq!(run(BitOp::LeadingZeros, 32, 0), 32);
    assert_eq!(run(BitOp::LeadingZeros, 32, 0x0010_0000), 11);
    assert_eq!(run(BitOp::LeadingZeros, 64, 0), 64);
    assert_eq!(run(BitOp::LeadingZeros, 64, 1), 63);
    assert_eq!(run(BitOp::LeadingZeros, 64, 1u64 << 63), 0);

    // TrailingZeros across u8, u32, u64
    assert_eq!(run(BitOp::TrailingZeros, 8, 0), 8);
    assert_eq!(run(BitOp::TrailingZeros, 8, 1), 0);
    assert_eq!(run(BitOp::TrailingZeros, 8, 0x80), 7);
    assert_eq!(run(BitOp::TrailingZeros, 32, 0), 32);
    assert_eq!(run(BitOp::TrailingZeros, 32, 0x0010_0000), 20);
    assert_eq!(run(BitOp::TrailingZeros, 64, 0), 64);
    assert_eq!(run(BitOp::TrailingZeros, 64, 1u64 << 63), 63);
    assert_eq!(run(BitOp::TrailingZeros, 64, u64::MAX), 0);

    // SwapBytes across u8, u16, u32, u64
    assert_eq!(run(BitOp::SwapBytes, 8, 0xab), 0xab);
    assert_eq!(run(BitOp::SwapBytes, 16, 0x1234), 0x3412);
    assert_eq!(run(BitOp::SwapBytes, 32, 0x1234_5678), 0x7856_3412);
    assert_eq!(
        run(BitOp::SwapBytes, 64, 0x8102_0304_0506_0708),
        0x0807_0605_0403_0281
    );
    assert_eq!(
        run(BitOp::SwapBytes, 64, 0x0123_4567_89ab_cdef),
        0xefcd_ab89_6745_2301
    );

    // Signed bit_op and non-byte-multiple SwapBytes fail closed.
    let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    assert!(
        selector()
            .bit_op(BitOp::LeadingZeros, i32_ty, out, input)
            .is_err()
    );
    let u24_ty = IntegerType::new(IntegerSign::Unsigned, 24).unwrap();
    assert!(
        selector()
            .bit_op(BitOp::SwapBytes, u24_ty, out, input)
            .is_err()
    );

    // 128-bit u128 LeadingZeros, TrailingZeros, CountOnes, and SwapBytes on Alpha VM.
    let u128_ty = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    let v_in = ValueId::new(10).unwrap();
    let v_out = ValueId::new(11).unwrap();
    let run_u128_narrow = |op: BitOp, val: u128| -> u64 {
        let mut sel = selector();
        sel.set_wide_values(vec![(v_in, 0)]);
        sel.wide_constant(v_in, semantic_vocabulary::IntegerValue::Unsigned(val))
            .unwrap();
        sel.bit_op(op, u128_ty, v_out, v_in).unwrap();
        eval_selected_with_locals(&sel.code, &[], v_out, 2).unwrap()
    };
    assert_eq!(run_u128_narrow(BitOp::LeadingZeros, 0), 128);
    assert_eq!(run_u128_narrow(BitOp::LeadingZeros, 1), 127);
    assert_eq!(run_u128_narrow(BitOp::LeadingZeros, 1u128 << 64), 63);
    assert_eq!(run_u128_narrow(BitOp::LeadingZeros, 1u128 << 127), 0);
    assert_eq!(run_u128_narrow(BitOp::TrailingZeros, 0), 128);
    assert_eq!(run_u128_narrow(BitOp::TrailingZeros, 1), 0);
    assert_eq!(run_u128_narrow(BitOp::TrailingZeros, 1u128 << 64), 64);
    assert_eq!(run_u128_narrow(BitOp::TrailingZeros, 1u128 << 127), 127);
    assert_eq!(run_u128_narrow(BitOp::CountOnes, 0), 0);
    assert_eq!(run_u128_narrow(BitOp::CountOnes, u128::MAX), 128);
    assert_eq!(
        run_u128_narrow(
            BitOp::CountOnes,
            0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128
        ),
        64
    );

    let mut sel = selector();
    sel.set_wide_values(vec![(v_in, 0), (v_out, 2)]);
    let sample = 0x0102_0304_0506_0708_1112_1314_1516_1718u128;
    sel.wide_constant(v_in, semantic_vocabulary::IntegerValue::Unsigned(sample))
        .unwrap();
    sel.bit_op(BitOp::SwapBytes, u128_ty, v_out, v_in).unwrap();
    let out_lo = ValueId::new(900).unwrap();
    let out_hi = ValueId::new(901).unwrap();
    let mut lo_code = sel.code.clone();
    lo_code.extend([
        Instruction::LocalAddress(2),
        Instruction::Load(Value(out_lo), SCRATCH),
    ]);
    let mut hi_code = sel.code;
    hi_code.extend([
        Instruction::LocalAddress(2),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Load(Value(out_hi), SCRATCH),
    ]);
    let lo = eval_selected_with_locals(&lo_code, &[], out_lo, 4).unwrap();
    let hi = eval_selected_with_locals(&hi_code, &[], out_hi, 4).unwrap();
    assert_eq!(u128::from(lo) | (u128::from(hi) << 64), sample.swap_bytes());
}

#[test]
fn allocation_sees_rewritten_successors_and_preserves_parallel_copies() {
    let machine = selector().machine;
    let id = |index| BlockId::new(index).unwrap();
    let jump = |index| Instruction::Jump(Label::Block(machine, id(index)));
    let block = |index, target| Block {
        id: id(index),
        parameters: vec![],
        has_structural_parameters: false,
        code: vec![
            Instruction::Label(Label::Block(machine, id(index))),
            jump(target),
        ],
    };
    let arg = ValueId::new(1).unwrap();
    let param = ValueId::new(2).unwrap();
    let mut entry = block(1, 2);
    entry.parameters.push(arg);
    let mut transfer = block(4, 5);
    transfer.code.splice(
        1..1,
        [
            Instruction::Mov(Fixed(128), Value(arg)),
            Instruction::Mov(Value(param), Fixed(128)),
        ],
    );
    let mut receiver = block(5, 1);
    receiver.parameters.push(param);
    let mut function = SelectedFunction {
        machine,
        locals: 0,
        entry: id(1),
        prologue: vec![],
        blocks: vec![entry, block(2, 3), block(3, 4), transfer, receiver],
        indirect_targets: vec![],
        uses_indirect_dispatch: false,
    };
    function.optimize();
    let (code, accesses) = function.into_allocation_input();
    assert_eq!(code[1], jump(4));
    assert_eq!(accesses[0].successors, [id(4)]);
    assert_eq!(accesses[3].instructions[0].reads, [arg]);
    assert_eq!(accesses[3].successors, [id(5)]);
    assert_eq!(accesses[4].parameters, [param]);
    assert_eq!(accesses[4].successors, [id(1)]);
}

#[test]
fn scalar_representation_view_handles_boolean_byte_and_rejects_invalid_pairs() {
    use semantic_vocabulary::{ClosedIntegerType, IeeeFloatFormat};

    let src = ValueId::new(1).unwrap();
    let dst = ValueId::new(2).unwrap();
    let u8_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let i8_ty = ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 8).unwrap());
    let u16_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 16).unwrap());
    let f32_ty = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let u64_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    // Positive twins: bool -> u8, bool -> i8, u8 -> bool, i8 -> bool.
    for (from, to) in [
        (ClosedScalarType::Boolean, u8_ty),
        (ClosedScalarType::Boolean, i8_ty),
        (u8_ty, ClosedScalarType::Boolean),
        (i8_ty, ClosedScalarType::Boolean),
    ] {
        for bit in [0u64, 1u64] {
            let mut sel = selector();
            sel.scalar_representation_view(from, to, dst, src).unwrap();
            assert_eq!(eval_selected(&sel.code, &[(src, bit)], dst).unwrap(), bit);
        }
    }

    // Negative twins: mismatched widths (bool -> u16, f32 -> u64).
    assert!(
        selector()
            .scalar_representation_view(ClosedScalarType::Boolean, u16_ty, dst, src)
            .is_err()
    );
    assert!(
        selector()
            .scalar_representation_view(f32_ty, u64_ty, dst, src)
            .is_err()
    );
}

#[test]
fn sorted_local_address_and_return_cleanup_and_invoke_no_normal_select_cleanly() {
    use calling_conventions::{CallSignature, evaluate_call_plan};
    use legalized_operations::{LegalizedScalarCall, LegalizedScalarReturnValue};
    use semantic_vocabulary::{ClosedIntegerType, OperationId};
    use target_vocabulary::{CallSiteOwner, NativeCallOrigin};

    // Sorted locals resolve sparse PlaceIds to their original slot indices.
    let mut sel = selector();
    let p10 = PlaceId::new(10).unwrap();
    let p2 = PlaceId::new(2).unwrap();
    let p7 = PlaceId::new(7).unwrap();
    sel.set_locals(vec![(p2, 1), (p7, 2), (p10, 0)]);
    sel.local_address(p10).unwrap();
    sel.local_address(p2).unwrap();
    sel.local_address(p7).unwrap();
    assert_eq!(
        sel.code,
        [
            Instruction::LocalAddress(0),
            Instruction::LocalAddress(1),
            Instruction::LocalAddress(2),
        ]
    );
    assert!(sel.local_address(PlaceId::new(99).unwrap()).is_err());

    let callee = MachineId::new(2).unwrap();
    let empty_sig = CallSignature {
        parameters: vec![],
        result: None,
    };
    let call_plan = evaluate_call_plan(CallingPolicy::Alpha, &empty_sig).unwrap();
    let mk_call = || LegalizedScalarCall {
        suspension_crossing: None,
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
        source: NativeCallOrigin::Authored,
        target: NativeCallTarget::Machine(callee),
        call_plan: call_plan.clone(),
        arguments: std::sync::Arc::from([]),
        result_placement: None,
        structural_result: None,
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: std::sync::Arc::from([]),
        crash_continuations: std::sync::Arc::from([]),
    };

    // InvokeNoNormal emits direct Call followed by Trap.
    let mut sel_no_normal = selector();
    sel_no_normal.invoke_no_normal(&mk_call()).unwrap();
    assert_eq!(
        sel_no_normal.code,
        [
            Instruction::Call(Label::Function(callee)),
            Instruction::Trap
        ]
    );

    // ReturnCleanup runs cleanup calls before moving the return value, leaving frame, and returning.
    let ret_val = ValueId::new(5).unwrap();
    let u64_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let mut sel_cleanup = selector();
    sel_cleanup
        .return_cleanup(
            &LegalizedScalarReturnValue::Value {
                value: ret_val,
                scalar_type: u64_ty,
            },
            &[(
                CallSiteOwner::Operation(OperationId::new(2).unwrap()),
                mk_call(),
            )],
        )
        .unwrap();
    assert_eq!(
        sel_cleanup.code,
        [
            Instruction::Call(Label::Function(callee)),
            Instruction::Mov(RESULT, Value(ret_val)),
            Instruction::LeaveFrame,
            Instruction::Return,
        ]
    );
}

#[test]
fn local_scalar_arrays_round_trip_signed_and_unsigned_widths_and_edge_cleanups() {
    use calling_conventions::{
        CallSignature, CallingPolicy, evaluate_call_plan, terminal_layout::StructuralLayouts,
    };
    use legalized_operations::LegalizedScalarSuccessor;
    use semantic_vocabulary::{EdgeId, ObligationId, OperationId, ScalarType, StructuralTypeId};
    use target_vocabulary::{CallSiteOwner, NativeCallOrigin, ValueBinding};
    use terminal_psi::{
        ArrayExtent, StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    let make_array_storage = |scalar: ScalarType, len: u64| {
        let leaf_id = StructuralTypeId::new(1).unwrap();
        let arr_id = StructuralTypeId::new(2).unwrap();
        let rows = [
            StructuralTypeDeclaration {
                declaration_identity: TerminalIdentityIndex(1),
                quotient_carrier: None,
                id: leaf_id,
                identity: TerminalIdentityIndex(1),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(scalar),
                scalar_restriction: None,
                requires: vec![],
            },
            StructuralTypeDeclaration {
                declaration_identity: TerminalIdentityIndex(2),
                quotient_carrier: None,
                id: arr_id,
                identity: TerminalIdentityIndex(2),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::FixedArray {
                    element: leaf_id,
                    length: ArrayExtent::Literal(len),
                },
                scalar_restriction: None,
                requires: vec![],
            },
        ];
        StructuralLayouts::new(&rows)
            .unwrap()
            .scalar_array_storage(arr_id)
            .unwrap()
    };

    let v = |n| ValueId::new(n).unwrap();
    let place = PlaceId::new(1).unwrap();

    // Test 1-, 2-, 4-, and 8-byte signed and unsigned arrays with fixed-index
    // establish, runtime-index store, and fixed-index readback.
    let cases: &[(ScalarType, u8, u32, [u64; 3], u64)] = &[
        (
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap()),
            1,
            1,
            [0, 127, 255],
            201,
        ),
        (
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap()),
            1,
            1,
            [(-128i64) as u64, (-1i64) as u64, 127],
            (-42i64) as u64,
        ),
        (
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap()),
            2,
            2,
            [0, 0x1234, 0xffff],
            0xabcd,
        ),
        (
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 16).unwrap()),
            2,
            2,
            [(-32768i64) as u64, (-1i64) as u64, 32767],
            (-12345i64) as u64,
        ),
        (
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
            4,
            4,
            [0, 0x1234_5678, 0xffff_ffff],
            0xdead_beef,
        ),
        (
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap()),
            4,
            4,
            [(i32::MIN as i64) as u64, (-1i64) as u64, i32::MAX as u64],
            (-987_654_321i64) as u64,
        ),
        (
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
            8,
            8,
            [0, 0x0123_4567_89ab_cdef, u64::MAX],
            0xfedc_ba98_7654_3210,
        ),
        (
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap()),
            8,
            8,
            [i64::MIN as u64, (-1i64) as u64, i64::MAX as u64],
            (-999_999_999_999i64) as u64,
        ),
    ];

    for &(scalar, byte_size, stride, init_vals, overwrite_val) in cases {
        let storage = make_array_storage(scalar, 3);
        let words = (storage.shape().byte_size as usize)
            .div_ceil(WORD_BYTES as usize)
            .max(1);
        let mut sel = selector();
        sel.set_locals(vec![(place, 0)]);
        sel.set_array_locals(vec![(place, storage)]);

        sel.establish_scalar_array(place, &[v(1), v(2), v(3)], storage)
            .unwrap();
        // Fixed-index readback of element 0 (tests negative MIN values).
        sel.read_local_scalar_array(place, &[StructuralPathSegment::FixedIndex(0)], &[], v(6))
            .unwrap();
        let res0 = eval_selected_with_locals(
            &sel.code,
            &[
                (v(1), init_vals[0]),
                (v(2), init_vals[1]),
                (v(3), init_vals[2]),
            ],
            v(6),
            words,
        )
        .unwrap();
        assert_eq!(res0, init_vals[0], "fixed read elem 0 for {scalar:?}");

        // Runtime-index store into index 1, then fixed-index read of index 1.
        let mut sel_rw = selector();
        sel_rw.set_locals(vec![(place, 0)]);
        sel_rw.set_array_locals(vec![(place, storage)]);
        sel_rw
            .establish_scalar_array(place, &[v(1), v(2), v(3)], storage)
            .unwrap();
        let ob = ObligationId::new(1).unwrap();
        let rt_op = LegalizedRuntimeIndexOperand {
            operand: abstract_operations::values::AbstractResult {
                value: v(4),
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
            },
            stride,
            extent: Some(3),
            obligation: ob,
            accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
        };
        let rt_path = [StructuralPathSegment::RuntimeIndex {
            index: v(4),
            obligation: ob,
        }];
        sel_rw
            .store_local_scalar_array(place, &rt_path, &[rt_op], v(5), 0, byte_size)
            .unwrap();
        sel_rw
            .read_local_scalar_array(place, &rt_path, &[rt_op], v(6))
            .unwrap();
        let res1 = eval_selected_with_locals(
            &sel_rw.code,
            &[
                (v(1), init_vals[0]),
                (v(2), init_vals[1]),
                (v(3), init_vals[2]),
                (v(4), 1),
                (v(5), overwrite_val),
            ],
            v(6),
            words,
        )
        .unwrap();
        assert_eq!(res1, overwrite_val, "runtime store/read for {scalar:?}");
    }

    // Fail-closed controls: out-of-bounds fixed index, wrong store width, unknown place.
    let u16_storage = make_array_storage(
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap()),
        2,
    );
    let mut bad = selector();
    bad.set_locals(vec![(place, 0)]);
    bad.set_array_locals(vec![(place, u16_storage)]);
    assert!(
        bad.read_local_scalar_array(place, &[StructuralPathSegment::FixedIndex(2)], &[], v(6))
            .is_err()
    );
    assert!(
        bad.store_local_scalar_array(
            place,
            &[StructuralPathSegment::FixedIndex(0)],
            &[],
            v(5),
            0,
            4,
        )
        .is_err()
    );
    assert!(
        bad.read_local_scalar_array(
            PlaceId::new(99).unwrap(),
            &[StructuralPathSegment::FixedIndex(0)],
            &[],
            v(6),
        )
        .is_err()
    );

    // Edge cleanup calls execute before parallel block-parameter copies and jump.
    let callee = MachineId::new(2).unwrap();
    let empty_sig = CallSignature {
        parameters: vec![],
        result: None,
    };
    let call_plan = evaluate_call_plan(CallingPolicy::Alpha, &empty_sig).unwrap();
    let cleanup_call = LegalizedScalarCall {
        suspension_crossing: None,
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
        source: NativeCallOrigin::Authored,
        target: NativeCallTarget::Machine(callee),
        call_plan,
        arguments: std::sync::Arc::from([]),
        result_placement: None,
        structural_result: None,
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: std::sync::Arc::from([]),
        crash_continuations: std::sync::Arc::from([]),
    };
    let target_block = BlockId::new(4).unwrap();
    let succ = LegalizedScalarSuccessor {
        edge: EdgeId::new(1).unwrap(),
        target: target_block,
        bindings: vec![ValueBinding {
            parameter: v(2),
            argument: v(1),
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        }],
        structural_bindings: vec![],
        work: vec![].into(),
        cleanup_calls: vec![(
            CallSiteOwner::Operation(OperationId::new(3).unwrap()),
            cleanup_call,
        )]
        .into(),
    };
    let mut sel_edge = selector();
    sel_edge.successor(&succ).unwrap();
    assert_eq!(
        sel_edge.code,
        [
            Instruction::Call(Label::Function(callee)),
            Instruction::Mov(Fixed(FIRST_STAGING), Value(v(1))),
            Instruction::Mov(Value(v(2)), Fixed(FIRST_STAGING)),
            Instruction::Jump(Label::Block(MachineId::new(1).unwrap(), target_block)),
        ]
    );
}

#[test]
fn local_records_zeroing_and_byte_sequences_execute_on_alpha_vm() {
    use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, StructuralAccess, StructuralArgument, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    let v = |n| ValueId::new(n).unwrap();
    let p = |n| PlaceId::new(n).unwrap();
    let f = |n: u64| StructuralFieldId::new(n).unwrap();
    let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let i16_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 16).unwrap());
    let i32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    // Build a mixed-width packed record: (u8 @0, i16 @2, i32 @4, u64 @8, bool @16, erased).
    let rec_id = StructuralTypeId::new(1).unwrap();
    let field_decl = |id: u32, relevance: BindingRelevance, field_type: StructuralFieldType| {
        StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex(id),
            inline_carrier: None,
            id: f(u64::from(id)),
            identity: TerminalIdentityIndex(id),
            relevance,
            field_type,
            storage: None,
        }
    };
    let rows = vec![StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex(1),
        quotient_carrier: None,
        id: rec_id,
        identity: TerminalIdentityIndex(1),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::Record {
            fields: vec![
                field_decl(
                    1,
                    BindingRelevance::Relevant,
                    StructuralFieldType::Scalar(u8_scalar),
                ),
                field_decl(
                    2,
                    BindingRelevance::Relevant,
                    StructuralFieldType::Scalar(i16_scalar),
                ),
                field_decl(
                    3,
                    BindingRelevance::Relevant,
                    StructuralFieldType::Scalar(i32_scalar),
                ),
                field_decl(
                    4,
                    BindingRelevance::Relevant,
                    StructuralFieldType::Scalar(u64_scalar),
                ),
                field_decl(
                    5,
                    BindingRelevance::Relevant,
                    StructuralFieldType::Scalar(ScalarType::Boolean),
                ),
                field_decl(
                    6,
                    BindingRelevance::Erased,
                    StructuralFieldType::Erased {
                        type_identity: TerminalIdentityIndex(99),
                        scalar: None,
                    },
                ),
            ],
            storage: StructuralRecordStorage::Packed,
        },
        scalar_restriction: None,
        requires: vec![],
    }];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let mut rec_fields = Vec::new();
    collect_record_fields(&resolver, p(1), rec_id, &mut rec_fields).unwrap();
    rec_fields.sort_unstable_by_key(|&(key, _)| key);
    assert_eq!(rec_fields.len(), 5);
    assert_eq!(rec_fields[0].1.offset, 0);
    assert_eq!(rec_fields[1].1.offset, 2);
    assert_eq!(rec_fields[2].1.offset, 4);
    assert_eq!(rec_fields[3].1.offset, 8);
    assert_eq!(rec_fields[4].1.offset, 16);

    // Establish, read every field (including negative signed i16/i32), then overwrite i32 and read back.
    let inits = vec![
        RecordFieldInitializer {
            field: f(1),
            value: RecordFieldValue::Scalar {
                value: v(1),
                range_obligation: None,
            },
        },
        RecordFieldInitializer {
            field: f(2),
            value: RecordFieldValue::Scalar {
                value: v(2),
                range_obligation: None,
            },
        },
        RecordFieldInitializer {
            field: f(3),
            value: RecordFieldValue::PendingScalar { value: v(3) },
        },
        RecordFieldInitializer {
            field: f(4),
            value: RecordFieldValue::Scalar {
                value: v(4),
                range_obligation: None,
            },
        },
        RecordFieldInitializer {
            field: f(5),
            value: RecordFieldValue::Uninitialized,
        },
    ];
    let inputs = [
        (v(1), 0xeau64),
        (v(2), (-12345i64) as u64),
        (v(3), (-987_654_321i64) as u64),
        (v(4), 0x0123_4567_89ab_cdef),
        (v(5), 1u64),
        (v(6), (-42i64) as u64),
    ];
    for (field_id, expected) in [
        (f(1), 0xeau64),
        (f(2), (-12345i64) as u64),
        (f(3), (-987_654_321i64) as u64),
        (f(4), 0x0123_4567_89ab_cdef),
    ] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0)]);
        sel.record_fields = rec_fields.clone();
        sel.establish_fields(p(1), None, &inits).unwrap();
        sel.read_local_field(p(1), None, field_id, v(7)).unwrap();
        assert_eq!(
            eval_selected_with_locals(&sel.code, &inputs, v(7), 3).unwrap(),
            expected
        );
    }

    // Store bool into previously Uninitialized field 5 and overwrite i32 field 3.
    let mut sel_store = selector();
    sel_store.set_locals(vec![(p(1), 0)]);
    sel_store.record_fields = rec_fields.clone();
    sel_store.establish_fields(p(1), None, &inits).unwrap();
    sel_store
        .store_local_field(p(1), f(5), v(5), 16, 1)
        .unwrap();
    sel_store.store_local_field(p(1), f(3), v(6), 4, 4).unwrap();
    sel_store.read_local_field(p(1), None, f(3), v(7)).unwrap();
    assert_eq!(
        eval_selected_with_locals(&sel_store.code, &inputs, v(7), 3).unwrap(),
        (-42i64) as u64
    );

    // Fail-closed controls for records: wrong offset, wrong width, projected structural init, unknown field.
    assert!(sel_store.store_local_field(p(1), f(3), v(6), 0, 4).is_err());
    assert!(sel_store.store_local_field(p(1), f(3), v(6), 4, 8).is_err());
    assert!(sel_store.read_local_field(p(1), None, f(6), v(7)).is_err());
    assert!(
        sel_store
            .establish_fields(
                p(1),
                None,
                &[RecordFieldInitializer {
                    field: f(1),
                    value: RecordFieldValue::Structural(StructuralArgument {
                        place: p(2),
                        access: StructuralAccess::Owned,
                        path: vec![StructuralPathSegment::FixedIndex(0)],
                    }),
                }],
            )
            .is_err()
    );

    // Cross the eight-word threshold, including a partial final word.
    for byte_size in [24u32, 64, 65, 80] {
        let words = (byte_size as usize).div_ceil(WORD_BYTES as usize);
        let mut sel_zero = selector();
        sel_zero.set_locals(vec![(p(1), 0)]);
        // Dirty the first and last word before zeroing.
        sel_zero.local_address(p(1)).unwrap();
        sel_zero.code.extend([
            Instruction::Imm(RIGHT_SCRATCH, 0xdead_beef_cafe_babe),
            Instruction::Store(SCRATCH, RIGHT_SCRATCH),
            Instruction::Imm(AUXILIARY, (words as u64 - 1) * WORD_BYTES),
            Instruction::Add(SCRATCH, AUXILIARY),
            Instruction::Store(SCRATCH, RIGHT_SCRATCH),
        ]);
        sel_zero.zero_local_words(p(1), byte_size).unwrap();
        // Read first and last word and OR-sum them; must be 0.
        sel_zero.local_address(p(1)).unwrap();
        sel_zero.code.extend([
            Instruction::Load(Value(v(1)), SCRATCH),
            Instruction::Imm(AUXILIARY, (words as u64 - 1) * WORD_BYTES),
            Instruction::Add(SCRATCH, AUXILIARY),
            Instruction::Load(RIGHT_SCRATCH, SCRATCH),
            Instruction::Add(Value(v(1)), RIGHT_SCRATCH),
        ]);
        assert_eq!(
            eval_selected_with_locals(&sel_zero.code, &[], v(1), words).unwrap(),
            0,
            "zero_local_words failed for {byte_size} bytes"
        );
    }

    // Local byte sequence literal (16-byte descriptor) + bounded owned buffer.
    let payload = b"Hello,Alpha";
    let mut sel_bytes = selector();
    sel_bytes.set_locals(vec![(p(1), 0), (p(2), 4), (p(3), 7)]);
    sel_bytes.set_byte_locals(vec![
        (p(1), LocalByteSequence::ViewSlot { writable: false }),
        (p(2), LocalByteSequence::BoundedOwned { capacity: 16 }),
        (p(3), LocalByteSequence::ViewSlot { writable: false }),
    ]);
    sel_bytes.set_value_types(vec![
        (v(3), ClosedScalarType::try_from(u8_scalar).unwrap()),
        (v(4), ClosedScalarType::try_from(u32_scalar).unwrap()),
    ]);

    // Literal length + 1-byte, 4-byte, and 8-byte reads + empty literal.
    sel_bytes
        .establish_byte_sequence_literal(p(1), payload)
        .unwrap();
    sel_bytes
        .establish_byte_sequence_literal(p(3), b"")
        .unwrap();
    sel_bytes.byte_sequence_length(p(1), 8, v(5)).unwrap();
    assert_eq!(
        eval_selected_with_locals(&sel_bytes.code, &[], v(5), 9).unwrap(),
        11
    );

    // Read trailing byte at index 10 ('a' = 0x61) and 4-byte LE chunk at index 6 ("Alph").
    let mut sel_lit_read = sel_bytes.code.clone();
    {
        let mut s = selector();
        s.places = sel_bytes.places.clone();
        s.byte_sequence_read(
            p(1),
            v(1),
            ClosedScalarType::try_from(u32_scalar).unwrap(),
            v(5),
        )
        .unwrap();
        sel_lit_read.extend(s.code);
    }
    assert_eq!(
        eval_selected_with_locals(&sel_lit_read, &[(v(1), 6)], v(5), 9).unwrap(),
        u64::from(u32::from_le_bytes(*b"Alph"))
    );

    // Copy literal into BoundedOwned buffer, overwrite byte + u32, check length and read back.
    let mut sel_owned = selector();
    sel_owned.places = sel_bytes.places.clone();
    sel_owned.values = sel_bytes.values.clone();
    sel_owned.zero_local_words(p(2), 24).unwrap();
    sel_owned
        .establish_byte_sequence_literal(p(1), payload)
        .unwrap();
    sel_owned.byte_sequence_length(p(1), 8, v(1)).unwrap();
    sel_owned.byte_sequence_store(p(2), p(1), v(1)).unwrap();
    sel_owned.byte_sequence_write(p(2), v(2), v(3)).unwrap();
    sel_owned
        .byte_sequence_read(
            p(2),
            v(2),
            ClosedScalarType::try_from(u8_scalar).unwrap(),
            v(5),
        )
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(
            &sel_owned.code,
            &[(v(1), 0), (v(2), 10), (v(3), b'!' as u64)],
            v(5),
            9,
        )
        .unwrap(),
        u64::from(b'!')
    );
    // Verify BoundedOwned length reads back 11 from offset 0.
    let mut sel_owned_len = selector();
    sel_owned_len.places = sel_bytes.places.clone();
    sel_owned_len.zero_local_words(p(2), 24).unwrap();
    sel_owned_len
        .establish_byte_sequence_literal(p(1), payload)
        .unwrap();
    sel_owned_len.byte_sequence_length(p(1), 8, v(1)).unwrap();
    sel_owned_len.byte_sequence_store(p(2), p(1), v(1)).unwrap();
    sel_owned_len.byte_sequence_length(p(2), 0, v(5)).unwrap();
    assert_eq!(
        eval_selected_with_locals(&sel_owned_len.code, &[(v(1), 0)], v(5), 9).unwrap(),
        11
    );

    // Fail-closed controls for byte sequences: write to immutable literal, wrong length offset.
    assert!(sel_owned.byte_sequence_write(p(1), v(2), v(3)).is_err());
    assert!(sel_owned.byte_sequence_length(p(1), 0, v(5)).is_err());
    assert!(sel_owned.byte_sequence_length(p(2), 8, v(5)).is_err());
}

#[test]
fn local_sums_case_dispatch_and_structural_copies_execute_on_alpha_vm() {
    use calling_conventions::{ConventionalSumCaseLayout, PackedFieldLayout, ValueShape};
    use semantic_vocabulary::{
        BlockId, ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, StructuralAccess, StructuralArgument, StructuralCaseDeclaration,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    let v = |n| ValueId::new(n).unwrap();
    let p = |n| PlaceId::new(n).unwrap();
    let f = |n: u64| StructuralFieldId::new(n).unwrap();
    let c = |n: u64| StructuralCaseId::new(n).unwrap();
    let b = |n: u64| BlockId::new(n).unwrap();
    let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let i16_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 16).unwrap());
    let i32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let i16_closed = ClosedScalarType::try_from(i16_scalar).unwrap();
    let i32_closed = ClosedScalarType::try_from(i32_scalar).unwrap();
    let u64_closed = ClosedScalarType::try_from(u64_scalar).unwrap();

    let field_decl = |id: u32, field_type: StructuralFieldType| StructuralFieldDeclaration {
        declaration_identity: TerminalIdentityIndex(id),
        inline_carrier: None,
        id: f(u64::from(id)),
        identity: TerminalIdentityIndex(id),
        relevance: BindingRelevance::Relevant,
        field_type,
        storage: None,
    };
    let inner_id = StructuralTypeId::new(1).unwrap();
    let sum_id = StructuralTypeId::new(2).unwrap();
    let outer_id = StructuralTypeId::new(3).unwrap();
    let rows = vec![
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            id: inner_id,
            identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    field_decl(1, StructuralFieldType::Scalar(u64_scalar)),
                    field_decl(2, StructuralFieldType::Scalar(i32_scalar)),
                ],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: vec![],
        },
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(2),
            quotient_carrier: None,
            id: sum_id,
            identity: TerminalIdentityIndex(2),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Mixed {
                fields: vec![field_decl(10, StructuralFieldType::Scalar(u8_scalar))],
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: TerminalIdentityIndex(100),
                        id: c(1),
                        identity: TerminalIdentityIndex(100),
                        fields: vec![],
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: TerminalIdentityIndex(101),
                        id: c(2),
                        identity: TerminalIdentityIndex(101),
                        fields: vec![
                            field_decl(11, StructuralFieldType::Scalar(i16_scalar)),
                            field_decl(12, StructuralFieldType::Scalar(i32_scalar)),
                        ],
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: TerminalIdentityIndex(102),
                        id: c(3),
                        identity: TerminalIdentityIndex(102),
                        fields: vec![
                            field_decl(13, StructuralFieldType::Structural(inner_id)),
                            field_decl(
                                14,
                                StructuralFieldType::ByteSequence(
                                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                                        access: Some(StructuralAccess::SharedBorrow),
                                    },
                                ),
                            ),
                        ],
                    },
                ],
            },
            scalar_restriction: None,
            requires: vec![],
        },
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(3),
            quotient_carrier: None,
            id: outer_id,
            identity: TerminalIdentityIndex(3),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    field_decl(20, StructuralFieldType::Scalar(u8_scalar)),
                    field_decl(21, StructuralFieldType::Structural(inner_id)),
                ],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: vec![],
        },
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let sum_layout = resolver.sum_layout(sum_id).unwrap();
    assert_eq!(sum_layout.discriminant, SumDiscriminantEncoding::Tagged);

    let mut fields_tbl = Vec::new();
    let mut cases_tbl = Vec::new();
    collect_sum_fields(
        &resolver,
        p(1),
        sum_id,
        &sum_layout,
        &mut fields_tbl,
        &mut cases_tbl,
    )
    .unwrap();
    collect_record_fields(&resolver, p(2), inner_id, &mut fields_tbl).unwrap();
    collect_record_fields(&resolver, p(3), outer_id, &mut fields_tbl).unwrap();
    fields_tbl.sort_unstable_by_key(|&(key, _)| key);
    cases_tbl.sort_unstable_by_key(|&(key, _)| key);

    let sum_words = (sum_layout.shape.byte_size as usize).div_ceil(8).max(1);
    let inner_words = 2usize; // 16 bytes
    let outer_words = 3usize; // 24 bytes
    let total_words = sum_words + inner_words + outer_words + 6;
    let base_locals = vec![
        (p(1), 0),
        (p(2), sum_words),
        (p(3), sum_words + inner_words),
        (p(4), sum_words + inner_words + outer_words),
    ];

    // 1. Tagged sum establish (case 2 with common u8 + signed i16/i32), membership, field read, and case terminator dispatch.
    let scalar = |field, value| RecordFieldInitializer {
        field,
        value: RecordFieldValue::Scalar {
            value,
            range_obligation: None,
        },
    };
    let case2_inits = vec![
        scalar(f(10), v(1)),
        scalar(f(11), v(2)),
        scalar(f(12), v(3)),
    ];
    let sum_inputs = [
        (v(1), 0x7bu64),
        (v(2), (-321i64) as u64),
        (v(3), (-123_456i64) as u64),
    ];
    let mut sel_sum = selector();
    sel_sum.set_locals(base_locals.clone());
    sel_sum.record_fields = fields_tbl.clone();
    sel_sum.sum_cases = cases_tbl.clone();
    sel_sum
        .establish_case(p(1), c(2), &case2_inits, &sum_layout)
        .unwrap();
    // Check membership for case 2 (tag 1) -> 1, and case 1 (tag 0) -> 0.
    sel_sum
        .case_membership(
            p(1),
            1,
            sum_layout.tag_byte_offset,
            sum_layout.tag_shape.byte_size as u8,
            sum_layout.discriminant,
            v(4),
        )
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(&sel_sum.code, &sum_inputs, v(4), total_words).unwrap(),
        1
    );
    let mut sel_neg_mem = selector();
    sel_neg_mem.set_locals(base_locals.clone());
    sel_neg_mem.record_fields = fields_tbl.clone();
    sel_neg_mem.sum_cases = cases_tbl.clone();
    sel_neg_mem
        .establish_case(p(1), c(2), &case2_inits, &sum_layout)
        .unwrap();
    sel_neg_mem
        .case_membership(
            p(1),
            0,
            sum_layout.tag_byte_offset,
            sum_layout.tag_shape.byte_size as u8,
            sum_layout.discriminant,
            v(4),
        )
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(&sel_neg_mem.code, &sum_inputs, v(4), total_words).unwrap(),
        0
    );

    // Direct common field read (case = None) and case payload read (case = Some(c(2))).
    let mut sel_read = selector();
    sel_read.set_locals(base_locals.clone());
    sel_read.record_fields = fields_tbl.clone();
    sel_read.sum_cases = cases_tbl.clone();
    sel_read
        .establish_case(p(1), c(2), &case2_inits, &sum_layout)
        .unwrap();
    sel_read
        .read_local_field(p(1), Some(c(2)), f(11), v(4))
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(&sel_read.code, &sum_inputs, v(4), total_words).unwrap(),
        (-321i64) as u64
    );

    // StructuralCase terminator: dispatch tagged sum and deliver signed i16 + i32 payloads.
    let f11_off = sum_layout.cases[1].fields[0].byte_offset;
    let f12_off = sum_layout.cases[1].fields[1].byte_offset;
    let mut sel_disp = selector();
    sel_disp.set_locals(base_locals.clone());
    sel_disp.record_fields = fields_tbl.clone();
    sel_disp.sum_cases = cases_tbl.clone();
    sel_disp
        .establish_case(p(1), c(2), &case2_inits, &sum_layout)
        .unwrap();
    let case_succs = vec![
        CaseBranch {
            target: b(10),
            case_tag: 0,
            payloads: vec![],
            structural_bindings: &[],
            cleanup_calls: &[],
        },
        CaseBranch {
            target: b(11),
            case_tag: 1,
            payloads: vec![
                CasePayloadLoad {
                    field_byte_offset: f11_off,
                    destination: v(4),
                    scalar_type: i16_closed,
                },
                CasePayloadLoad {
                    field_byte_offset: f12_off,
                    destination: v(5),
                    scalar_type: i32_closed,
                },
            ],
            structural_bindings: &[],
            cleanup_calls: &[],
        },
    ];
    sel_disp
        .emit_case_dispatch(p(1), 0, &sum_layout, &case_succs)
        .unwrap();
    let exit_label = sel_disp.label();
    sel_disp.code.extend([
        Instruction::Label(Label::Block(sel_disp.machine, b(10))),
        Instruction::Imm(Value(v(6)), 999),
        Instruction::Jump(exit_label),
        Instruction::Label(Label::Block(sel_disp.machine, b(11))),
        Instruction::Mov(Value(v(6)), Value(v(4))),
        Instruction::Add(Value(v(6)), Value(v(5))),
        Instruction::Label(exit_label),
    ]);
    assert_eq!(
        eval_selected_with_locals(
            &sel_disp.code,
            &[
                (v(1), 0x7b),
                (v(2), (-321i64) as u64),
                (v(3), (-123_456i64) as u64),
                (v(4), 0),
                (v(5), 0)
            ],
            v(6),
            total_words,
        )
        .unwrap(),
        ((-321i64) + (-123_456i64)) as u64
    );

    // Field stores put the case selector at the end of the container
    // path and carry the field ID separately. A whole-place copy has no
    // such field to consume the selector.
    let mut selected = Selector {
        resolver: Some(StructuralLayoutResolver::new(&rows).unwrap()),
        record_fields: fields_tbl.clone(),
        sum_cases: cases_tbl.clone(),
        ..selector()
    };
    selected.set_place_types(vec![(p(1), sum_id), (p(2), inner_id)]);
    selected.set_locals(base_locals.clone());
    let payload = [StructuralPathSegment::Case(c(2))];
    selected
        .establish_case(p(1), c(2), &case2_inits, &sum_layout)
        .unwrap();
    selected
        .store_projected_field(p(1), &payload, &[], f(11), v(1), f11_off, 2)
        .unwrap();
    selected
        .read_local_field(p(1), Some(c(2)), f(11), v(4))
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(&selected.code, &sum_inputs, v(4), total_words).unwrap(),
        0x7b
    );
    selected
        .read_local_field(p(1), Some(c(2)), f(12), v(4))
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(&selected.code, &sum_inputs, v(4), total_words).unwrap(),
        (-123_456i64) as u64
    );

    selected.code.clear();
    selected
        .establish_case(p(1), c(3), &case2_inits[..1], &sum_layout)
        .unwrap();
    selected
        .establish_fields(p(2), None, &[scalar(f(1), v(1)), scalar(f(2), v(3))])
        .unwrap();
    let view = StructuralArgument {
        place: p(1),
        access: StructuralAccess::Owned,
        path: vec![StructuralPathSegment::Case(c(3))],
    };
    selected.place_meta_mut(p(4)).byte_local =
        Some(LocalByteSequence::ViewSlot { writable: false });
    selected
        .establish_byte_sequence_literal(p(4), b"payload")
        .unwrap();
    selected
        .structural_byte_view_field_store(&view, Some(f(14)), &[], p(4))
        .unwrap();

    let offset = sum_layout.cases[2].fields[0].byte_offset;
    selected
        .store_projected_structural_field(p(1), &view.path, &[], Some(f(13)), p(2), offset, 16)
        .unwrap();
    selected
        .read_projected_field(
            p(1),
            &[
                StructuralPathSegment::Case(c(3)),
                StructuralPathSegment::Field(TerminalIdentityIndex(13)),
            ],
            None,
            f(2),
            v(4),
        )
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(&selected.code, &sum_inputs, v(4), total_words).unwrap(),
        (-123_456i64) as u64
    );

    selected
        .structural_byte_sequence_field_length(&view, Some(f(14)), &[], v(4))
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(&selected.code, &sum_inputs, v(4), total_words).unwrap(),
        7
    );
    assert!(
        selected
            .resolve_local_path(
                p(1),
                &[
                    StructuralPathSegment::Case(c(2)),
                    StructuralPathSegment::Case(c(2)),
                    StructuralPathSegment::Field(TerminalIdentityIndex(11))
                ],
                &[]
            )
            .is_err()
    );
    assert!(
        selected
            .store_projected_field(p(1), &payload, &[], f(11), v(1), f11_off + 1, 2)
            .is_err()
    );
    assert!(
        selected
            .store_projected_field(
                p(1),
                &[StructuralPathSegment::Case(c(1))],
                &[],
                f(11),
                v(1),
                f11_off,
                2
            )
            .is_err()
    );
    assert!(
        selected
            .read_projected_field(p(1), &payload, Some(c(2)), f(11), v(4))
            .is_err()
    );
    assert!(selected.resolve_local_path(p(1), &payload, &[]).is_err());
    assert!(
        selected
            .store_projected_structural_field(p(1), &payload, &[], None, p(2), offset, 16)
            .is_err()
    );

    // 2. ZeroSentinel sum: case 0 (all-zero) vs case 1 (nonzero u64 at offset 0).
    let zs_layout = ConventionalSumLayout {
        shape: ValueShape::integer(8, 8),
        tag_byte_offset: 0,
        tag_shape: ValueShape::integer(8, 8),
        case_tag_values: None,
        common_fields: vec![],
        payload_byte_offset: 0,
        cases: vec![
            ConventionalSumCaseLayout { fields: vec![] },
            ConventionalSumCaseLayout {
                fields: vec![PackedFieldLayout {
                    shape: ValueShape::integer(8, 8),
                    byte_offset: 0,
                }],
            },
        ],
        discriminant: SumDiscriminantEncoding::ZeroSentinel,
    };
    for (active_case, init_payload, expect_is_zero, expect_is_some, expect_dispatched) in [
        (c(1), vec![], 1u64, 0u64, 111u64),
        (
            c(2),
            vec![scalar(f(30), v(1))],
            0u64,
            1u64,
            0xfeed_face_cafe_1234u64,
        ),
    ] {
        let mut sel_zs = selector();
        sel_zs.set_locals(vec![(p(1), 0)]);
        sel_zs.sum_cases = vec![((p(1), c(1)), 0), ((p(1), c(2)), 1)];
        sel_zs.record_fields = vec![(
            (p(1), Some(c(2)), f(30)),
            FieldLayout {
                offset: 0,
                byte_size: 8,
                scalar_type: Some(u64_closed),
            },
        )];
        sel_zs
            .establish_case(p(1), active_case, &init_payload, &zs_layout)
            .unwrap();
        sel_zs
            .case_membership(p(1), 0, 0, 8, SumDiscriminantEncoding::ZeroSentinel, v(2))
            .unwrap();
        sel_zs
            .case_membership(p(1), 1, 0, 8, SumDiscriminantEncoding::ZeroSentinel, v(3))
            .unwrap();
        assert_eq!(
            eval_selected_with_locals(
                &sel_zs.code,
                &[(v(1), 0xfeed_face_cafe_1234), (v(2), 9), (v(3), 9)],
                v(2),
                2,
            )
            .unwrap(),
            expect_is_zero
        );
        assert_eq!(
            eval_selected_with_locals(
                &sel_zs.code,
                &[(v(1), 0xfeed_face_cafe_1234), (v(2), 9), (v(3), 9)],
                v(3),
                2,
            )
            .unwrap(),
            expect_is_some
        );

        let mut sel_zs_disp = selector();
        sel_zs_disp.places = sel_zs.places.clone();
        sel_zs_disp.sum_cases = sel_zs.sum_cases.clone();
        sel_zs_disp.record_fields = sel_zs.record_fields.clone();
        sel_zs_disp
            .establish_case(p(1), active_case, &init_payload, &zs_layout)
            .unwrap();
        let zs_succs = vec![
            CaseBranch {
                target: b(20),
                case_tag: 0,
                payloads: vec![],
                structural_bindings: &[],
                cleanup_calls: &[],
            },
            CaseBranch {
                target: b(21),
                case_tag: 1,
                payloads: vec![CasePayloadLoad {
                    field_byte_offset: 0,
                    destination: v(2),
                    scalar_type: u64_closed,
                }],
                structural_bindings: &[],
                cleanup_calls: &[],
            },
        ];
        sel_zs_disp
            .emit_case_dispatch(p(1), 0, &zs_layout, &zs_succs)
            .unwrap();
        let done = sel_zs_disp.label();
        sel_zs_disp.code.extend([
            Instruction::Label(Label::Block(sel_zs_disp.machine, b(20))),
            Instruction::Imm(Value(v(3)), 111),
            Instruction::Jump(done),
            Instruction::Label(Label::Block(sel_zs_disp.machine, b(21))),
            Instruction::Mov(Value(v(3)), Value(v(2))),
            Instruction::Label(done),
        ]);
        assert_eq!(
            eval_selected_with_locals(
                &sel_zs_disp.code,
                &[(v(1), 0xfeed_face_cafe_1234), (v(2), 0)],
                v(3),
                2,
            )
            .unwrap(),
            expect_dispatched
        );
    }

    // 3. Nested structural field init + StoreStructuralField + unrolled & looped byte copies.
    let mut sel_copy = selector();
    sel_copy.set_locals(base_locals.clone());
    sel_copy.record_fields = fields_tbl.clone();
    sel_copy.sum_cases = cases_tbl.clone();
    // Establish inner record p(2) = { f1 = 0x1122334455667788, f2 = -777 }
    sel_copy
        .establish_fields(p(2), None, &[scalar(f(1), v(1)), scalar(f(2), v(2))])
        .unwrap();
    // Establish outer record p(3) = { f20 = 0x55, f21 = Structural(p(2)) }, then copy whole p(3) -> p(4) (24 bytes),
    // and test looped copy (> 32 bytes: 45 bytes) from p(3) -> p(4).
    sel_copy
        .establish_fields(
            p(3),
            None,
            &[
                scalar(f(20), v(3)),
                RecordFieldInitializer {
                    field: f(21),
                    value: RecordFieldValue::Structural(StructuralArgument {
                        place: p(2),
                        access: StructuralAccess::Owned,
                        path: vec![],
                    }),
                },
            ],
        )
        .unwrap();
    sel_copy
        .store_local_structural_field(p(4), None, p(3), 0, 24)
        .unwrap();
    // Read nested inner.f2 from p(4) at offset 8 (f21) + 8 (f2) = 16.
    sel_copy.local_address(p(4)).unwrap();
    sel_copy.code.extend([
        Instruction::Imm(RIGHT_SCRATCH, 16),
        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
    ]);
    sel_copy.load_le_bytes(v(4), 4, i32_closed).unwrap();
    assert_eq!(
        eval_selected_with_locals(
            &sel_copy.code,
            &[
                (v(1), 0x1122_3344_5566_7788),
                (v(2), (-777i64) as u64),
                (v(3), 0x55),
            ],
            v(4),
            total_words,
        )
        .unwrap(),
        (-777i64) as u64
    );

    // Exercise both sides of the unroll threshold and a partial final
    // word. The last copied byte and the following sentinel must survive.
    for size in [16u32, 24, 40, 45, 47] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 6)]);
        for (place, offset, byte) in [(p(1), size - 1, 0xab), (p(2), size, 0xcd)] {
            sel.local_address(place).unwrap();
            sel.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                Instruction::Imm(AUXILIARY, byte),
                Instruction::StoreByte(SCRATCH, AUXILIARY),
            ]);
        }
        sel.copy_local_bytes(p(2), 0, p(1), 0, size).unwrap();
        sel.local_address(p(2)).unwrap();
        sel.code.extend([
            Instruction::Imm(RIGHT_SCRATCH, u64::from(size - 1)),
            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            Instruction::LoadByte(Value(v(1)), SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            Instruction::LoadByte(RIGHT_SCRATCH, SCRATCH),
            Instruction::Add(Value(v(1)), RIGHT_SCRATCH),
        ]);
        assert_eq!(
            eval_selected_with_locals(&sel.code, &[], v(1), 12).unwrap(),
            0xab + 0xcd,
            "copy of {size} bytes"
        );
    }

    // Fail-closed controls: non-zero whole-local store offset, field store geometry mismatch, invalid ZeroSentinel tag.
    assert!(
        sel_copy
            .store_local_structural_field(p(4), None, p(3), 8, 24)
            .is_err()
    );
    assert!(
        sel_copy
            .store_local_structural_field(p(3), Some(f(21)), p(2), 0, 16)
            .is_err()
    );
    assert!(
        sel_copy
            .case_membership(p(1), 2, 0, 8, SumDiscriminantEncoding::ZeroSentinel, v(4))
            .is_err()
    );
    assert!(
        sel_copy
            .case_membership(p(1), 0, 0, 3, SumDiscriminantEncoding::Tagged, v(4))
            .is_err()
    );
}

#[test]
fn write_subslice_concat_equal_and_predicates_execute_on_alpha_vm() {
    use semantic_vocabulary::ScalarType;
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let v = |n| ValueId::new(n).unwrap();
    let p = |n| PlaceId::new(n).unwrap();
    let u8_closed = ClosedScalarType::try_from(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
    ))
    .unwrap();
    let i32_closed = ClosedScalarType::try_from(ScalarType::Integer(
        IntegerType::new(IntegerSign::Signed, 32).unwrap(),
    ))
    .unwrap();
    let whole = |place: PlaceId, length: ValueId| ByteSequenceOperand::Whole {
        source: StructuralArgument {
            place,
            access: StructuralAccess::SharedBorrow,
            path: vec![],
        },
        length,
    };

    // 1. HostedWriteByteI32 emits opcode 0x12 WRITE bytes to Alpha stdout.
    let mut sel_write = selector();
    sel_write.set_value_types(vec![
        (v(1), i32_closed),
        (v(2), i32_closed),
        (v(3), i32_closed),
    ]);
    sel_write.hosted_write_byte_i32(false, v(1)).unwrap();
    sel_write.hosted_write_byte_i32(false, v(2)).unwrap();
    sel_write.hosted_write_byte_i32(false, v(3)).unwrap();
    let (ret, out) = eval_selected_with_locals_and_output(
        &sel_write.code,
        &[
            (v(1), b'O' as u64),
            (v(2), b'K' as u64),
            (v(3), b'\n' as u64),
        ],
        v(1),
        0,
    )
    .unwrap();
    assert_eq!(ret, b'O' as u64);
    assert_eq!(out, b"OK\n");
    // Fail-closed: non-unit result or non-i32 source.
    assert!(sel_write.hosted_write_byte_i32(true, v(1)).is_err());
    sel_write.set_value_types(vec![(v(4), u8_closed)]);
    assert!(sel_write.hosted_write_byte_i32(false, v(4)).is_err());

    // 2. Subslice (read-only + writable views), concatenation, and byte equality.
    // p(1): literal "Hello, " (7B, 2-word descriptor)
    // p(2): literal "xxAlpha!yy" (10B, 2-word descriptor)
    // p(3): read-only ViewSlot subslice of p(2)[2..8] == "Alpha!" (2 words)
    // p(4): BoundedOwned(24) concat p(1) + p(3) == "Hello, Alpha!" (4 words)
    // p(5): literal "Hello, Alpha!" (13B, 2 words)
    // p(6): literal "Hello, Alpha?" (13B, 2 words)
    // p(7): writable ViewSlot subslice of p(4)[7..13] (2 words)
    let mut sel = selector();
    sel.set_locals(vec![
        (p(1), 0),
        (p(2), 3),
        (p(3), 7),
        (p(4), 9),
        (p(5), 13),
        (p(6), 17),
        (p(7), 21),
    ]);
    sel.set_byte_locals(vec![
        (p(1), LocalByteSequence::ViewSlot { writable: false }),
        (p(2), LocalByteSequence::ViewSlot { writable: false }),
        (p(3), LocalByteSequence::ViewSlot { writable: false }),
        (p(4), LocalByteSequence::BoundedOwned { capacity: 24 }),
        (p(5), LocalByteSequence::ViewSlot { writable: false }),
        (p(6), LocalByteSequence::ViewSlot { writable: false }),
        (p(7), LocalByteSequence::ViewSlot { writable: true }),
    ]);
    sel.set_value_types(vec![(v(10), u8_closed)]);

    sel.establish_byte_sequence_literal(p(1), b"Hello, ")
        .unwrap();
    sel.establish_byte_sequence_literal(p(2), b"xxAlpha!yy")
        .unwrap();
    sel.establish_byte_sequence_literal(p(5), b"Hello, Alpha!")
        .unwrap();
    sel.establish_byte_sequence_literal(p(6), b"Hello, Alpha?")
        .unwrap();
    sel.byte_sequence_subslice(p(3), p(2), v(1), v(2)).unwrap();
    sel.byte_sequence_length(p(1), 8, v(3)).unwrap();
    sel.byte_sequence_length(p(3), 8, v(4)).unwrap();
    sel.byte_sequence_concat(p(4), &whole(p(1), v(3)), &whole(p(3), v(4)))
        .unwrap();
    sel.byte_sequence_length(p(4), 0, v(5)).unwrap();
    sel.byte_sequence_length(p(5), 8, v(6)).unwrap();
    sel.byte_sequence_equal(&whole(p(4), v(5)), &whole(p(5), v(6)), v(7))
        .unwrap();
    sel.byte_sequence_equal(&whole(p(4), v(5)), &whole(p(6), v(6)), v(8))
        .unwrap();
    // Mutate p(4)[12] from '!' to '?' through writable subslice p(7) = p(4)[7..13], index 5.
    sel.byte_sequence_subslice(p(7), p(4), v(3), v(5)).unwrap();
    sel.byte_sequence_write(p(7), v(9), v(10)).unwrap();
    sel.byte_sequence_equal(&whole(p(4), v(5)), &whole(p(6), v(6)), v(11))
        .unwrap();

    let base_inputs = [
        (v(1), 2),
        (v(2), 8),
        (v(3), 0),
        (v(4), 0),
        (v(5), 0),
        (v(6), 0),
        (v(7), 9),
        (v(8), 9),
        (v(9), 5),
        (v(10), b'?' as u64),
        (v(11), 9),
    ];
    // Before mutation: p(4) == "Hello, Alpha!" (v(7) == 1), p(4) != "Hello, Alpha?" (v(8) == 0).
    assert_eq!(
        eval_selected_with_locals(&sel.code, &base_inputs, v(7), 23).unwrap(),
        1
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &base_inputs, v(8), 23).unwrap(),
        0
    );
    // After mutation through writable subslice: p(4) == "Hello, Alpha?" (v(11) == 1)!
    assert_eq!(
        eval_selected_with_locals(&sel.code, &base_inputs, v(11), 23).unwrap(),
        1
    );
    // Fail-closed: cannot write through read-only ViewSlot p(3) or escalate shared->mutable subslice.
    assert!(sel.byte_sequence_write(p(3), v(9), v(10)).is_err());
    assert!(sel.byte_sequence_subslice(p(7), p(3), v(1), v(2)).is_err());

    // 3. All 4 ByteSequencePredicates: NonEmpty, NoNul, AsciiOnly, and exhaustive RFC 3629 ValidUtf8.
    let pred_samples: &[&[u8]] = &[
        b"",
        b"hello",
        b"a\0b",
        b"\x7f",
        b"\x80",
        b"\xbf",
        // Valid 2-, 3-, 4-byte UTF-8 boundary codepoints
        "\u{0080}".as_bytes(),
        "\u{07ff}".as_bytes(),
        "\u{0800}".as_bytes(),
        "\u{d7ff}".as_bytes(),
        "\u{e000}".as_bytes(),
        "\u{ffff}".as_bytes(),
        "\u{10000}".as_bytes(),
        "\u{10ffff}".as_bytes(),
        "a\u{00e9}\u{2603}\u{1f600}z".as_bytes(),
        // Overlong encodings (must reject)
        &[0xc0, 0x80],
        &[0xc1, 0xbf],
        &[0xe0, 0x80, 0x80],
        &[0xe0, 0x9f, 0xbf],
        &[0xf0, 0x80, 0x80, 0x80],
        &[0xf0, 0x8f, 0xbf, 0xbf],
        // UTF-16 surrogates U+D800..U+DFFF (must reject)
        &[0xed, 0xa0, 0x80],
        &[0xed, 0xbf, 0xbf],
        // Out-of-range > U+10FFFF (must reject)
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xf5, 0x80, 0x80, 0x80],
        // Truncated multi-byte sequences (must reject)
        &[0xc2],
        &[0xe2, 0x82],
        &[0xf0, 0x9f, 0x98],
    ];
    for &sample in pred_samples {
        for predicate in ByteSequencePredicate::ALL {
            let mut sp = selector();
            sp.set_locals(vec![(p(1), 0)]);
            sp.set_byte_locals(vec![(
                p(1),
                LocalByteSequence::ViewSlot { writable: false },
            )]);
            sp.establish_byte_sequence_literal(p(1), sample).unwrap();
            sp.byte_sequence_length(p(1), 8, v(1)).unwrap();
            sp.byte_sequence_predicate(&whole(p(1), v(1)), predicate, v(2))
                .unwrap();
            let actual = eval_selected_with_locals(
                &sp.code,
                &[(v(1), 0)],
                v(2),
                (sample.len() + 16).div_ceil(8),
            )
            .unwrap();
            let expected = u64::from(predicate.holds_for(sample));
            assert_eq!(
                actual, expected,
                "predicate {predicate:?} mismatch on {sample:02x?}"
            );
        }
    }
}

#[test]
fn element_views_structural_arrays_and_references_execute_on_alpha_vm() {
    use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, BindingRelevance, StructuralAccess, StructuralArgument,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    let v = |n| ValueId::new(n).unwrap();
    let p = |n| PlaceId::new(n).unwrap();
    let f = |n: u64| StructuralFieldId::new(n).unwrap();
    let i32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let i32_closed = ClosedScalarType::try_from(i32_scalar).unwrap();
    let u64_closed = ClosedScalarType::try_from(u64_scalar).unwrap();

    let elem_id = StructuralTypeId::new(1).unwrap();
    let arr_id = StructuralTypeId::new(2).unwrap();
    let mut_view_id = StructuralTypeId::new(3).unwrap();
    let shared_view_id = StructuralTypeId::new(4).unwrap();
    let rec_id = StructuralTypeId::new(5).unwrap();
    let struct_arr_id = StructuralTypeId::new(6).unwrap();

    let decl =
        |id: StructuralTypeId, raw: u32, shape: StructuralTypeShape| StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(raw),
            quotient_carrier: None,
            id,
            identity: TerminalIdentityIndex(raw),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: vec![],
        };
    let rows = vec![
        decl(elem_id, 1, StructuralTypeShape::PrimitiveScalar(i32_scalar)),
        decl(
            arr_id,
            2,
            StructuralTypeShape::FixedArray {
                element: elem_id,
                length: ArrayExtent::Literal(4),
            },
        ),
        decl(
            mut_view_id,
            3,
            StructuralTypeShape::ElementView {
                element: elem_id,
                access: Some(StructuralAccess::MutableBorrow),
            },
        ),
        decl(
            shared_view_id,
            4,
            StructuralTypeShape::ElementView {
                element: elem_id,
                access: Some(StructuralAccess::SharedBorrow),
            },
        ),
        decl(
            rec_id,
            5,
            StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(10),
                        inline_carrier: None,
                        id: f(10),
                        identity: TerminalIdentityIndex(10),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(u64_scalar),
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(11),
                        inline_carrier: None,
                        id: f(11),
                        identity: TerminalIdentityIndex(11),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(i32_scalar),
                        storage: None,
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        decl(
            struct_arr_id,
            6,
            StructuralTypeShape::FixedArray {
                element: rec_id,
                length: ArrayExtent::Literal(2),
            },
        ),
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let layouts = StructuralLayouts::new(&rows).unwrap();
    let array_storage = layouts.scalar_array_storage(arr_id).unwrap();
    let mut_view = resolve_local_element_view(&resolver, mut_view_id).unwrap();
    let shared_view = resolve_local_element_view(&resolver, shared_view_id).unwrap();
    let struct_arr_layout = resolve_structural_array_layout(&resolver, struct_arr_id).unwrap();
    assert_eq!(mut_view.stride, 4);
    assert_eq!(mut_view.element_width, Some(4));
    assert!(mut_view.writable);
    assert!(!shared_view.writable);
    assert_eq!(struct_arr_layout.stride, 16);
    assert_eq!(struct_arr_layout.element_byte_size, 16);
    assert_eq!(struct_arr_layout.length, 2);

    // 1. FixedArray -> Mutable ElementView -> Subslice [1..4] -> Write index 1 (backing index 2) -> Read back via backing array and subslice.
    let mut sel = selector();
    sel.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4), (p(4), 6)]);
    sel.set_array_locals(vec![(p(1), array_storage)]);
    sel.set_element_views(vec![
        (p(2), mut_view),
        (p(3), mut_view),
        (p(4), shared_view),
    ]);
    sel.set_value_types(vec![(v(7), i32_closed)]);

    sel.establish_scalar_array(p(1), &[v(1), v(2), v(3), v(4)], array_storage)
        .unwrap();
    sel.element_view_fixed_array(p(2), p(1), v(5)).unwrap();
    sel.element_view_subslice(p(3), p(2), v(6), v(5)).unwrap();
    sel.element_view_length(p(3), 8, v(8)).unwrap();
    sel.element_view_write(p(3), v(6), v(7)).unwrap();
    sel.element_view_read(p(3), v(6), i32_closed, v(9)).unwrap();
    sel.read_local_scalar_array(p(1), &[StructuralPathSegment::FixedIndex(2)], &[], v(10))
        .unwrap();

    let inputs = [
        (v(1), 10),
        (v(2), (-20i64) as u64),
        (v(3), 30),
        (v(4), (-40i64) as u64),
        (v(5), 4),
        (v(6), 1),
        (v(7), (-777i64) as u64),
        (v(8), 0),
        (v(9), 0),
        (v(10), 0),
    ];
    // Subslice [1..4] has length 3, element [1] == backing [2] == -777.
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(8), 10).unwrap(),
        3
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(9), 10).unwrap(),
        (-777i64) as u64
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(10), 10).unwrap(),
        (-777i64) as u64
    );

    // Fail-closed controls: write to shared view, escalate shared->mutable subslice, wrong length offset, scalar mismatch.
    assert!(sel.element_view_write(p(4), v(6), v(7)).is_err());
    assert!(sel.element_view_subslice(p(3), p(4), v(6), v(5)).is_err());
    assert!(sel.element_view_length(p(3), 0, v(8)).is_err());
    assert!(sel.element_view_read(p(3), v(6), u64_closed, v(9)).is_err());

    // 2. EstablishStructuralArray of 2 records + EstablishReference verifying stored address matches target.
    let mut rec_fields = Vec::new();
    collect_record_fields(&resolver, p(1), rec_id, &mut rec_fields).unwrap();
    collect_record_fields(&resolver, p(2), rec_id, &mut rec_fields).unwrap();
    rec_fields.sort_unstable_by_key(|&(key, _)| key);

    let mut sel_arr = selector();
    sel_arr.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4), (p(4), 8)]);
    sel_arr.record_fields = rec_fields;
    sel_arr.set_structural_arrays(vec![(p(3), struct_arr_layout)]);
    sel_arr
        .establish_fields(
            p(1),
            None,
            &[
                RecordFieldInitializer {
                    field: f(10),
                    value: RecordFieldValue::Scalar {
                        value: v(1),
                        range_obligation: None,
                    },
                },
                RecordFieldInitializer {
                    field: f(11),
                    value: RecordFieldValue::Scalar {
                        value: v(2),
                        range_obligation: None,
                    },
                },
            ],
        )
        .unwrap();
    sel_arr
        .establish_fields(
            p(2),
            None,
            &[
                RecordFieldInitializer {
                    field: f(10),
                    value: RecordFieldValue::Scalar {
                        value: v(3),
                        range_obligation: None,
                    },
                },
                RecordFieldInitializer {
                    field: f(11),
                    value: RecordFieldValue::Scalar {
                        value: v(4),
                        range_obligation: None,
                    },
                },
            ],
        )
        .unwrap();
    let owned_arg = |place| StructuralArgument {
        place,
        access: StructuralAccess::Owned,
        path: vec![],
    };
    sel_arr
        .establish_structural_array(p(3), &[owned_arg(p(1)), owned_arg(p(2))], 32)
        .unwrap();
    // EstablishReference p(4) -> &p(3), deref p(4) + 24 (element 1, field f(11) @ offset 8).
    sel_arr
        .establish_reference(p(4), p(3), &[], &[], false)
        .unwrap();
    sel_arr.local_address(p(4)).unwrap();
    sel_arr.code.extend([
        Instruction::Load(SCRATCH, SCRATCH),
        Instruction::Imm(RIGHT_SCRATCH, 24),
        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
    ]);
    sel_arr.load_le_bytes(v(5), 4, i32_closed).unwrap();
    assert_eq!(
        eval_selected_with_locals(
            &sel_arr.code,
            &[
                (v(1), 100),
                (v(2), (-11i64) as u64),
                (v(3), 200),
                (v(4), (-999i64) as u64),
            ],
            v(5),
            10,
        )
        .unwrap(),
        (-999i64) as u64
    );
    // Fail-closed: wrong structural array element count.
    assert!(
        sel_arr
            .establish_structural_array(p(3), &[owned_arg(p(1))], 32)
            .is_err()
    );
}

#[test]
fn projected_paths_and_establish_element_view_execute_on_alpha_vm() {
    use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, BindingRelevance, ByteSequenceCarrier, ElementViewRegion, StructuralAccess,
        StructuralArgument, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralPathSegment, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    let v = |n| ValueId::new(n).unwrap();
    let p = |n| PlaceId::new(n).unwrap();
    let f = |n: u64| StructuralFieldId::new(n).unwrap();
    let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let u16_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap());
    let i32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u8_closed = ClosedScalarType::try_from(u8_scalar).unwrap();
    let u16_closed = ClosedScalarType::try_from(u16_scalar).unwrap();
    let u64_closed = ClosedScalarType::try_from(u64_scalar).unwrap();

    let u8_ty = StructuralTypeId::new(1).unwrap();
    let u16_ty = StructuralTypeId::new(2).unwrap();
    let arr_u16_ty = StructuralTypeId::new(3).unwrap();
    let view_u16_shared = StructuralTypeId::new(4).unwrap();
    let view_u16_mut = StructuralTypeId::new(5).unwrap();
    let view_u8_shared = StructuralTypeId::new(6).unwrap();
    let rec_ty = StructuralTypeId::new(7).unwrap();
    let rec_arr_ty = StructuralTypeId::new(8).unwrap();
    let ref_rec_arr_ty = StructuralTypeId::new(9).unwrap();

    let field_decl = |id: u32, field_type: StructuralFieldType| StructuralFieldDeclaration {
        declaration_identity: TerminalIdentityIndex(id),
        inline_carrier: None,
        id: f(u64::from(id)),
        identity: TerminalIdentityIndex(id),
        relevance: BindingRelevance::Relevant,
        field_type,
        storage: None,
    };
    let make_ty = |id: StructuralTypeId, shape: StructuralTypeShape| StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex(id.get() as u32),
        quotient_carrier: None,
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: vec![],
    };
    let rows = vec![
        make_ty(u8_ty, StructuralTypeShape::PrimitiveScalar(u8_scalar)),
        make_ty(u16_ty, StructuralTypeShape::PrimitiveScalar(u16_scalar)),
        make_ty(
            arr_u16_ty,
            StructuralTypeShape::FixedArray {
                element: u16_ty,
                length: ArrayExtent::Literal(4),
            },
        ),
        make_ty(
            view_u16_shared,
            StructuralTypeShape::ElementView {
                element: u16_ty,
                access: Some(StructuralAccess::SharedBorrow),
            },
        ),
        make_ty(
            view_u16_mut,
            StructuralTypeShape::ElementView {
                element: u16_ty,
                access: Some(StructuralAccess::MutableBorrow),
            },
        ),
        make_ty(
            view_u8_shared,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }),
        ),
        make_ty(
            rec_ty,
            StructuralTypeShape::Record {
                fields: vec![
                    field_decl(10, StructuralFieldType::Scalar(u64_scalar)),
                    field_decl(11, StructuralFieldType::Scalar(i32_scalar)),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        make_ty(
            rec_arr_ty,
            StructuralTypeShape::FixedArray {
                element: rec_ty,
                length: ArrayExtent::Literal(2),
            },
        ),
        make_ty(
            ref_rec_arr_ty,
            StructuralTypeShape::Reference {
                referent: rec_arr_ty,
                access: StructuralAccess::SharedBorrow,
            },
        ),
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let layouts = StructuralLayouts::new(&rows).unwrap();
    let arr_storage = layouts.scalar_array_storage(arr_u16_ty).unwrap();
    let struct_arr_layout = resolve_structural_array_layout(&resolver, rec_arr_ty).unwrap();
    let view_shared_layout = resolve_local_element_view(&resolver, view_u16_shared).unwrap();
    let view_mut_layout = resolve_local_element_view(&resolver, view_u16_mut).unwrap();

    // 1. EstablishElementView(WholeCollection) on FixedArray[u16; 4] + EstablishElementView(WholeRepresentation) to u8 view.
    let mut sel = Selector {
        machine: MachineId::new(1).unwrap(),
        resolver: Some(StructuralLayoutResolver::new(&rows).unwrap()),
        native_geometry: None,
        result_passing: AlphaResultPassing::NoneOrZeroSized,
        sret_slot: None,
        call_descriptor_base: 0,
        call_descriptor_count: 0,
        call_copy_base: 0,
        call_copy_words: 0,
        owned_binding_scratch_base: 0,
        owned_binding_scratch_words: 0,
        record_fields: vec![],
        sum_cases: vec![],
        code: vec![],
        next_label: 0,
        descriptors: &[],
        known_constants: &[],
        indirect_targets: vec![],
        uses_indirect_dispatch: false,
        places: vec![],
        values: Vec::new(),
    };
    sel.set_locals(vec![(p(1), 0), (p(2), 1), (p(3), 3), (p(4), 5)]);
    sel.set_place_types(vec![
        (p(1), arr_u16_ty),
        (p(2), view_u16_shared),
        (p(3), view_u16_mut),
        (p(4), view_u8_shared),
    ]);
    sel.set_array_locals(vec![(p(1), arr_storage)]);
    sel.set_element_views(vec![(p(2), view_shared_layout), (p(3), view_mut_layout)]);
    sel.set_byte_locals(vec![(
        p(4),
        LocalByteSequence::ViewSlot { writable: false },
    )]);
    sel.set_value_types(vec![(v(5), u64_closed)]);
    sel.establish_scalar_array(p(1), &[v(1), v(2), v(3), v(4)], arr_storage)
        .unwrap();
    let shared_arg = |place| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };
    sel.establish_element_view(
        p(2),
        view_u16_shared,
        p(2),
        &shared_arg(p(1)),
        u16_ty,
        ElementViewRegion::WholeCollection,
        &[],
    )
    .unwrap();
    sel.element_view_read(p(2), v(5), u16_closed, v(6)).unwrap();
    sel.establish_element_view(
        p(4),
        view_u8_shared,
        p(4),
        &shared_arg(p(1)),
        u8_ty,
        ElementViewRegion::WholeRepresentation {
            source_length: v(7),
            obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
        },
        &[],
    )
    .unwrap();
    sel.byte_sequence_length(p(4), 8, v(8)).unwrap();
    sel.byte_sequence_read(p(4), v(9), u8_closed, v(10))
        .unwrap();
    let inputs = [
        (v(1), 0x1122),
        (v(2), 0x3344),
        (v(3), 0x5566),
        (v(4), 0x7788),
        (v(5), 2),
        (v(6), 0),
        (v(7), 4),
        (v(8), 0),
        (v(9), 5),
        (v(10), 0),
    ];
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(6), 7).unwrap(),
        0x5566
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(8), 7).unwrap(),
        8
    );
    // Element 2 is 0x5566 little-endian -> byte 4 = 0x66, byte 5 = 0x55.
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(10), 7).unwrap(),
        0x55
    );
    // Fail-closed: cannot derive mutable view p(3) from shared view p(2).
    assert!(
        sel.establish_element_view(
            p(3),
            view_u16_mut,
            p(3),
            &shared_arg(p(2)),
            u16_ty,
            ElementViewRegion::WholeCollection,
            &[],
        )
        .is_err()
    );

    // 2. Projected path through Referent -> FixedIndex(1) -> Field(11) on [Rec; 2] + canonical literal leaf copy.
    let mut rec_fields = Vec::new();
    collect_record_fields(&resolver, p(1), rec_ty, &mut rec_fields).unwrap();
    collect_record_fields(&resolver, p(2), rec_ty, &mut rec_fields).unwrap();
    rec_fields.sort_unstable_by_key(|&(key, _)| key);
    let mut sel_proj = Selector {
        machine: MachineId::new(1).unwrap(),
        resolver: Some(StructuralLayoutResolver::new(&rows).unwrap()),
        native_geometry: None,
        result_passing: AlphaResultPassing::NoneOrZeroSized,
        sret_slot: None,
        call_descriptor_base: 0,
        call_descriptor_count: 0,
        call_copy_base: 0,
        call_copy_words: 0,
        owned_binding_scratch_base: 0,
        owned_binding_scratch_words: 0,
        record_fields: rec_fields,
        sum_cases: vec![],
        code: vec![],
        next_label: 0,
        descriptors: &[],
        known_constants: &[],
        indirect_targets: vec![],
        uses_indirect_dispatch: false,
        places: vec![],
        values: Vec::new(),
    };
    sel_proj.set_locals(vec![
        (p(1), 0),
        (p(2), 2),
        (p(3), 4),
        (p(4), 8),
        (p(5), 9),
        (p(6), 13),
    ]);
    sel_proj.set_place_types(vec![
        (p(1), rec_ty),
        (p(2), rec_ty),
        (p(3), rec_arr_ty),
        (p(4), ref_rec_arr_ty),
        (p(5), view_u8_shared),
        (p(6), view_u8_shared),
    ]);
    sel_proj.set_structural_arrays(vec![(p(3), struct_arr_layout)]);
    sel_proj.set_byte_locals(vec![
        (p(5), LocalByteSequence::ViewSlot { writable: false }),
        (p(6), LocalByteSequence::ViewSlot { writable: false }),
    ]);
    sel_proj
        .establish_fields(
            p(1),
            None,
            &[
                RecordFieldInitializer {
                    field: f(10),
                    value: RecordFieldValue::Scalar {
                        value: v(1),
                        range_obligation: None,
                    },
                },
                RecordFieldInitializer {
                    field: f(11),
                    value: RecordFieldValue::Scalar {
                        value: v(2),
                        range_obligation: None,
                    },
                },
            ],
        )
        .unwrap();
    sel_proj
        .establish_fields(
            p(2),
            None,
            &[
                RecordFieldInitializer {
                    field: f(10),
                    value: RecordFieldValue::Scalar {
                        value: v(3),
                        range_obligation: None,
                    },
                },
                RecordFieldInitializer {
                    field: f(11),
                    value: RecordFieldValue::Scalar {
                        value: v(4),
                        range_obligation: None,
                    },
                },
            ],
        )
        .unwrap();
    let owned_arg = |place| StructuralArgument {
        place,
        access: StructuralAccess::Owned,
        path: vec![],
    };
    sel_proj
        .establish_structural_array(p(3), &[owned_arg(p(1)), owned_arg(p(2))], 32)
        .unwrap();
    sel_proj
        .establish_reference(p(4), p(3), &[], &[], false)
        .unwrap();
    sel_proj
        .read_local_projected_scalar(
            p(4),
            &[
                StructuralPathSegment::Referent,
                StructuralPathSegment::FixedIndex(1),
                StructuralPathSegment::Field(TerminalIdentityIndex(11)),
            ],
            &[],
            i32_scalar,
            v(5),
        )
        .unwrap();
    // Canonical byte literal p(5) copied via 16-byte copy_local_bytes into p(6) preserves (ptr, len)!
    sel_proj
        .establish_byte_sequence_literal(p(5), b"Alpha")
        .unwrap();
    sel_proj.copy_local_bytes(p(6), 0, p(5), 0, 16).unwrap();
    sel_proj
        .byte_sequence_read(p(6), v(6), u8_closed, v(7))
        .unwrap();
    let proj_inputs = [
        (v(1), 10),
        (v(2), (-1i64) as u64),
        (v(3), 20),
        (v(4), (-42i64) as u64),
        (v(5), 0),
        (v(6), 4),
        (v(7), 0),
    ];
    assert_eq!(
        eval_selected_with_locals(&sel_proj.code, &proj_inputs, v(5), 16).unwrap(),
        (-42i64) as u64
    );
    assert_eq!(
        eval_selected_with_locals(&sel_proj.code, &proj_inputs, v(7), 16).unwrap(),
        u64::from(b'a')
    );

    // 3. Structural ElementView (@[Rec]) accessed through a borrowed param pointer + FixedIndex(1).Field(11).
    let view_rec_shared = StructuralTypeId::new(10).unwrap();
    let view_rec_mut = StructuralTypeId::new(11).unwrap();
    drop(sel);
    drop(sel_proj);
    drop(resolver);
    let mut rows_with_rec_view = rows;
    rows_with_rec_view.push(make_ty(
        view_rec_shared,
        StructuralTypeShape::ElementView {
            element: rec_ty,
            access: Some(StructuralAccess::SharedBorrow),
        },
    ));
    rows_with_rec_view.push(make_ty(
        view_rec_mut,
        StructuralTypeShape::ElementView {
            element: rec_ty,
            access: Some(StructuralAccess::MutableBorrow),
        },
    ));
    let view_resolver = StructuralLayoutResolver::new(&rows_with_rec_view).unwrap();
    let rec_view_shared_layout =
        resolve_local_element_view(&view_resolver, view_rec_shared).unwrap();
    let rec_view_mut_layout = resolve_local_element_view(&view_resolver, view_rec_mut).unwrap();
    let mut rec_fields_param = Vec::new();
    collect_record_fields(&view_resolver, p(1), rec_ty, &mut rec_fields_param).unwrap();
    collect_record_fields(&view_resolver, p(2), rec_ty, &mut rec_fields_param).unwrap();
    rec_fields_param.sort_unstable_by_key(|&(key, _)| key);
    let mut sel_param = Selector {
        machine: MachineId::new(1).unwrap(),
        resolver: Some(view_resolver),
        native_geometry: None,
        result_passing: AlphaResultPassing::NoneOrZeroSized,
        sret_slot: None,
        call_descriptor_base: 0,
        call_descriptor_count: 0,
        call_copy_base: 0,
        call_copy_words: 0,
        owned_binding_scratch_base: 0,
        owned_binding_scratch_words: 0,
        record_fields: rec_fields_param,
        sum_cases: vec![],
        code: vec![],
        next_label: 0,
        descriptors: &[],
        known_constants: &[],
        indirect_targets: vec![],
        uses_indirect_dispatch: false,
        places: vec![],
        values: Vec::new(),
    };
    sel_param.set_locals(vec![
        (p(1), 0),
        (p(2), 2),
        (p(3), 4),
        (p(4), 8),
        (p(5), 10),
        (p(6), 11),
    ]);
    sel_param.set_param_pointers(vec![p(5)]);
    sel_param.set_readonly_param_places(vec![p(5)]);
    sel_param.set_place_types(vec![
        (p(1), rec_ty),
        (p(2), rec_ty),
        (p(3), rec_arr_ty),
        (p(4), view_rec_shared),
        (p(5), view_rec_shared),
        (p(6), view_rec_mut),
    ]);
    sel_param.set_structural_arrays(vec![(p(3), struct_arr_layout)]);
    sel_param.set_element_views(vec![
        (p(4), rec_view_shared_layout),
        (p(5), rec_view_shared_layout),
        (p(6), rec_view_mut_layout),
    ]);
    sel_param
        .establish_fields(
            p(1),
            None,
            &[
                RecordFieldInitializer {
                    field: f(10),
                    value: RecordFieldValue::Scalar {
                        value: v(1),
                        range_obligation: None,
                    },
                },
                RecordFieldInitializer {
                    field: f(11),
                    value: RecordFieldValue::Scalar {
                        value: v(2),
                        range_obligation: None,
                    },
                },
            ],
        )
        .unwrap();
    sel_param
        .establish_fields(
            p(2),
            None,
            &[
                RecordFieldInitializer {
                    field: f(10),
                    value: RecordFieldValue::Scalar {
                        value: v(3),
                        range_obligation: None,
                    },
                },
                RecordFieldInitializer {
                    field: f(11),
                    value: RecordFieldValue::Scalar {
                        value: v(4),
                        range_obligation: None,
                    },
                },
            ],
        )
        .unwrap();
    sel_param
        .establish_structural_array(p(3), &[owned_arg(p(1)), owned_arg(p(2))], 32)
        .unwrap();
    sel_param
        .establish_element_view(
            p(4),
            view_rec_shared,
            p(4),
            &StructuralArgument {
                place: p(3),
                access: StructuralAccess::SharedBorrow,
                path: vec![],
            },
            rec_ty,
            ElementViewRegion::WholeCollection,
            &[],
        )
        .unwrap();
    sel_param.local_address(p(4)).unwrap();
    sel_param.code.push(Instruction::Mov(TEMP1, SCRATCH));
    sel_param.raw_local_slot_address(p(5)).unwrap();
    sel_param.code.push(Instruction::Store(SCRATCH, TEMP1));
    assert!(
        sel_param
            .establish_element_view(
                p(6),
                view_rec_mut,
                p(6),
                &StructuralArgument {
                    place: p(5),
                    access: StructuralAccess::SharedBorrow,
                    path: vec![],
                },
                rec_ty,
                ElementViewRegion::WholeCollection,
                &[],
            )
            .is_err()
    );
    sel_param.element_view_length(p(5), 8, v(6)).unwrap();
    sel_param
        .read_local_projected_scalar(
            p(5),
            &[
                StructuralPathSegment::FixedIndex(1),
                StructuralPathSegment::Field(TerminalIdentityIndex(11)),
            ],
            &[],
            i32_scalar,
            v(5),
        )
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(&sel_param.code, &proj_inputs, v(6), 14).unwrap(),
        2
    );
    assert_eq!(
        eval_selected_with_locals(&sel_param.code, &proj_inputs, v(5), 14).unwrap(),
        (-42i64) as u64
    );
}

#[test]
fn structural_block_bindings_swap_and_escalation_execute_on_alpha_vm() {
    use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, StructuralAccess, StructuralArgument, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    let p = |id: u64| PlaceId::new(id).unwrap();
    let v = |id: u64| ValueId::new(id).unwrap();
    let f = |id: u64| StructuralFieldId::new(id).unwrap();
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u64_closed = ClosedScalarType::try_from(u64_scalar).unwrap();
    let rec_ty = StructuralTypeId::new(1).unwrap();
    let rows = vec![StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex(1),
        quotient_carrier: None,
        id: rec_ty,
        identity: TerminalIdentityIndex(1),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::Record {
            fields: vec![
                StructuralFieldDeclaration {
                    declaration_identity: TerminalIdentityIndex(10),
                    inline_carrier: None,
                    id: f(1),
                    identity: TerminalIdentityIndex(10),
                    field_type: StructuralFieldType::Scalar(u64_scalar),
                    relevance: BindingRelevance::Relevant,
                    storage: None,
                },
                StructuralFieldDeclaration {
                    declaration_identity: TerminalIdentityIndex(11),
                    inline_carrier: None,
                    id: f(2),
                    identity: TerminalIdentityIndex(11),
                    field_type: StructuralFieldType::Scalar(u64_scalar),
                    relevance: BindingRelevance::Relevant,
                    storage: None,
                },
            ],
            storage: StructuralRecordStorage::Packed,
        },
        scalar_restriction: None,
        requires: vec![],
    }];
    let binding =
        |parameter: PlaceId, place: PlaceId, access: StructuralAccess| LegalizedStructuralBinding {
            semantic: abstract_operations::AbstractStructuralBinding {
                parameter,
                argument: StructuralArgument {
                    place,
                    access,
                    path: vec![],
                },
            },
            indices: vec![].into(),
        };
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let mut rec_fields = Vec::new();
    for place in [p(1), p(2), p(3), p(4)] {
        collect_record_fields(&resolver, place, rec_ty, &mut rec_fields).unwrap();
    }
    rec_fields.sort_unstable_by_key(|&(key, _)| key);

    let mut sel = Selector {
        machine: MachineId::new(1).unwrap(),
        resolver: Some(resolver),
        native_geometry: None,
        result_passing: AlphaResultPassing::NoneOrZeroSized,
        sret_slot: None,
        call_descriptor_base: 0,
        call_descriptor_count: 0,
        call_copy_base: 0,
        call_copy_words: 0,
        owned_binding_scratch_base: 7,
        owned_binding_scratch_words: 4,
        record_fields: rec_fields,
        sum_cases: vec![],
        code: vec![],
        next_label: 0,
        descriptors: &[],
        known_constants: &[],
        indirect_targets: vec![],
        uses_indirect_dispatch: false,
        places: vec![],
        values: Vec::new(),
    };
    sel.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4), (p(4), 5), (p(5), 6)]);
    sel.set_param_pointers(vec![p(3), p(4), p(5)]);
    sel.set_readonly_param_places(vec![p(3)]);
    sel.set_block_structural_params(vec![
        (p(1), BlockParamKind::Owned { byte_size: 16 }),
        (p(2), BlockParamKind::Owned { byte_size: 16 }),
        (
            p(3),
            BlockParamKind::Borrowed {
                access: StructuralAccess::SharedBorrow,
                structural_type: rec_ty,
            },
        ),
        (
            p(4),
            BlockParamKind::Borrowed {
                access: StructuralAccess::SharedBorrow,
                structural_type: rec_ty,
            },
        ),
        (
            p(5),
            BlockParamKind::Borrowed {
                access: StructuralAccess::MutableBorrow,
                structural_type: rec_ty,
            },
        ),
    ]);
    sel.set_place_types(vec![
        (p(1), rec_ty),
        (p(2), rec_ty),
        (p(3), rec_ty),
        (p(4), rec_ty),
        (p(5), rec_ty),
    ]);

    // Fail-closed: cannot bind shared-borrow place p(3) to mutable block parameter p(5).
    assert!(
        sel.emit_structural_bindings(&[binding(p(5), p(3), StructuralAccess::SharedBorrow)], 0,)
            .is_err()
    );

    // Initialize p(1) = {11, 22}, p(2) = {33, 44}, bind p(3) -> p(1), p(4) -> p(2).
    sel.establish_fields(
        p(1),
        None,
        &[
            RecordFieldInitializer {
                field: f(1),
                value: RecordFieldValue::Scalar {
                    value: v(1),
                    range_obligation: None,
                },
            },
            RecordFieldInitializer {
                field: f(2),
                value: RecordFieldValue::Scalar {
                    value: v(2),
                    range_obligation: None,
                },
            },
        ],
    )
    .unwrap();
    sel.establish_fields(
        p(2),
        None,
        &[
            RecordFieldInitializer {
                field: f(1),
                value: RecordFieldValue::Scalar {
                    value: v(3),
                    range_obligation: None,
                },
            },
            RecordFieldInitializer {
                field: f(2),
                value: RecordFieldValue::Scalar {
                    value: v(4),
                    range_obligation: None,
                },
            },
        ],
    )
    .unwrap();
    sel.emit_structural_bindings(
        &[
            binding(p(3), p(1), StructuralAccess::SharedBorrow),
            binding(p(4), p(2), StructuralAccess::SharedBorrow),
        ],
        0,
    )
    .unwrap();
    // Simultaneous swap of owned p(1) <-> p(2) AND borrowed pointers p(3) <-> p(4)!
    // After swap: p(1) = {33, 44}, p(2) = {11, 22}, p(3) points to p(2) ({11, 22}), p(4) points to p(1) ({33, 44}).
    sel.emit_structural_bindings(
        &[
            binding(p(1), p(2), StructuralAccess::Owned),
            binding(p(2), p(1), StructuralAccess::Owned),
            binding(p(3), p(4), StructuralAccess::SharedBorrow),
            binding(p(4), p(3), StructuralAccess::SharedBorrow),
        ],
        0,
    )
    .unwrap();
    sel.read_local_field(p(1), None, f(1), v(5)).unwrap();
    sel.read_local_field(p(2), None, f(2), v(6)).unwrap();
    sel.read_local_field(p(3), None, f(1), v(7)).unwrap();
    sel.read_local_field(p(4), None, f(2), v(8)).unwrap();
    let inputs = [
        (v(1), 11),
        (v(2), 22),
        (v(3), 33),
        (v(4), 44),
        (v(5), 0),
        (v(6), 0),
        (v(7), 0),
        (v(8), 0),
    ];
    let _ = u64_closed;
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(5), 12).unwrap(),
        33
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(6), 12).unwrap(),
        22
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(7), 12).unwrap(),
        11
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(8), 12).unwrap(),
        44
    );
}

#[test]
fn alpha_owned_passing_and_packed_byte_loads_execute_on_alpha_vm() {
    use calling_conventions::{
        CallSignature, CallingPolicy, MachineRegister, ValueShape, evaluate_call_plan,
    };

    let plan = evaluate_call_plan(
        CallingPolicy::Alpha,
        &CallSignature {
            parameters: vec![
                ValueShape::integer(0, 1),
                ValueShape::integer(5, 4),
                ValueShape::integer(24, 8),
            ],
            result: Some(ValueShape::integer(24, 8)),
        },
    )
    .unwrap();
    assert_eq!(
        owned_argument(&plan.parameters[0]).unwrap(),
        OwnedArgPassing::ZeroSized
    );
    assert_eq!(
        owned_argument(&plan.parameters[1]).unwrap(),
        OwnedArgPassing::DirectWord {
            home: ArgHome::Register(Fixed(16)),
            byte_size: 5,
        }
    );
    assert_eq!(
        owned_argument(&plan.parameters[2]).unwrap(),
        OwnedArgPassing::IndirectCopy {
            home: ArgHome::Register(Fixed(17)),
            byte_size: 24,
        }
    );
    let wide_plan = evaluate_call_plan(
        CallingPolicy::Alpha,
        &CallSignature {
            parameters: vec![
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(5, 1),
                ValueShape::integer(24, 8),
                ValueShape::borrowed_reference(16, 8),
            ],
            result: None,
        },
    )
    .unwrap();
    assert_eq!(
        owned_argument(&wide_plan.parameters[8]).unwrap(),
        OwnedArgPassing::DirectWord {
            home: ArgHome::Stack(0),
            byte_size: 5,
        }
    );
    assert_eq!(
        owned_argument(&wide_plan.parameters[9]).unwrap(),
        OwnedArgPassing::IndirectCopy {
            home: ArgHome::Stack(8),
            byte_size: 24,
        }
    );
    assert_eq!(
        borrowed_argument(&wide_plan.parameters[10]).unwrap(),
        ArgHome::Stack(16)
    );
    assert_eq!(
        alpha_result_passing(plan.result.as_ref()).unwrap(),
        AlphaResultPassing::IndirectSret { byte_size: 24 }
    );
    let direct_plan = evaluate_call_plan(
        CallingPolicy::Alpha,
        &CallSignature {
            parameters: vec![],
            result: Some(ValueShape::integer(6, 2)),
        },
    )
    .unwrap();
    assert_eq!(
        alpha_result_passing(direct_plan.result.as_ref()).unwrap(),
        AlphaResultPassing::DirectWord { byte_size: 6 }
    );
    // Reject forged non-R0 indirect result placement.
    let mut forged = plan.result.clone().unwrap();
    forged.locations[0] = ValueLocation::Indirect {
        pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(16)),
        copy_stack_byte_offset: None,
        byte_size: 24,
        alignment: 8,
    };
    assert!(alpha_result_passing(Some(&forged)).is_err());

    // Execute load_packed_bytes_to for every byte width 0..=8 from a word containing 0x8877665544332211.
    let v = |id: u64| ValueId::new(id).unwrap();
    for width in 0u32..=8 {
        let mut sel = selector();
        sel.code.extend([
            Instruction::LocalAddress(0),
            Instruction::Imm(TEMP1, 0x8877_6655_4433_2211),
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::LocalAddress(0),
        ]);
        sel.load_packed_bytes_to(RESULT, width).unwrap();
        sel.code.push(Instruction::Mov(Value(v(1)), RESULT));
        let expected = if width == 8 {
            0x8877_6655_4433_2211
        } else {
            0x8877_6655_4433_2211 & ((1u64 << (width * 8)) - 1)
        };
        assert_eq!(
            eval_selected_with_locals(&sel.code, &[(v(1), 0)], v(1), 1).unwrap(),
            expected,
            "packed load width {width}"
        );
    }
    assert!(selector().load_packed_bytes_to(RESULT, 9).is_err());
}

#[test]
fn alpha_encoded_scalar_load_and_store_execute_on_alpha_vm() {
    use runtime_abi::ScalarStorageCodec;

    let v = |id: u64| ValueId::new(id).unwrap();
    let cases: &[(ScalarStorageCodec, u64, u64)] = &[
        (
            ScalarStorageCodec::Integer {
                byte_size: 1,
                sign: IntegerSign::Unsigned,
            },
            0xFE,
            0xFE,
        ),
        (
            ScalarStorageCodec::Integer {
                byte_size: 1,
                sign: IntegerSign::Signed,
            },
            (-5i64) as u64,
            (-5i64) as u64,
        ),
        (
            ScalarStorageCodec::Integer {
                byte_size: 1,
                sign: IntegerSign::Signed,
            },
            127,
            127,
        ),
        (
            ScalarStorageCodec::Integer {
                byte_size: 2,
                sign: IntegerSign::Signed,
            },
            (-200i64) as u64,
            (-200i64) as u64,
        ),
        (
            ScalarStorageCodec::Integer {
                byte_size: 3,
                sign: IntegerSign::Signed,
            },
            (-123_456i64) as u64,
            (-123_456i64) as u64,
        ),
        (
            ScalarStorageCodec::Integer {
                byte_size: 4,
                sign: IntegerSign::Signed,
            },
            (-1_000_000i64) as u64,
            (-1_000_000i64) as u64,
        ),
        (
            ScalarStorageCodec::Integer {
                byte_size: 5,
                sign: IntegerSign::Unsigned,
            },
            0x0000_00AA_BBCC_DDEE,
            0x0000_00AA_BBCC_DDEE,
        ),
        (
            ScalarStorageCodec::Integer {
                byte_size: 8,
                sign: IntegerSign::Signed,
            },
            (-42i64) as u64,
            (-42i64) as u64,
        ),
        (
            ScalarStorageCodec::Integer {
                byte_size: 8,
                sign: IntegerSign::Signed,
            },
            i64::MIN as u64,
            i64::MIN as u64,
        ),
        (
            ScalarStorageCodec::Integer {
                byte_size: 8,
                sign: IntegerSign::Unsigned,
            },
            u64::MAX,
            u64::MAX,
        ),
        (ScalarStorageCodec::Boolean, 1, 1),
    ];

    for &(codec, input, expected) in cases {
        let encoded = codec.encode().unwrap();
        let mut sel = selector();
        // Local 0 = target scalar slot (pre-filled with sentinel 0x5555.. to catch over-writes/stale upper bytes).
        // Local 1..3 = 16-byte `{ address, codec }` descriptor.
        sel.code.extend([
            Instruction::LocalAddress(0),
            Instruction::Imm(TEMP1, 0x5555_5555_5555_5555),
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::LocalAddress(0),
            Instruction::Mov(TEMP1, SCRATCH),
            Instruction::LocalAddress(1),
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Imm(TEMP2, encoded),
            Instruction::Store(SCRATCH, TEMP2),
            Instruction::LocalAddress(1),
        ]);
        sel.emit_store_encoded_scalar(Value(v(1)));
        sel.code.push(Instruction::LocalAddress(1));
        sel.emit_load_encoded_scalar(v(2));
        assert_eq!(
            eval_selected_with_locals(&sel.code, &[(v(1), input), (v(2), 0)], v(2), 3).unwrap(),
            expected,
            "encoded scalar round-trip failed for {codec:?}"
        );
    }
}

#[test]
fn structural_byte_sequence_and_view_fields_execute_on_alpha_vm() {
    use semantic_vocabulary::{ScalarType, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, ByteSequenceCarrier, StructuralAccess, StructuralArgument,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    let p = |id: u64| PlaceId::new(id).unwrap();
    let v = |id: u64| ValueId::new(id).unwrap();
    let f = |id: u64| StructuralFieldId::new(id).unwrap();
    let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let u8_closed = ClosedScalarType::try_from(u8_scalar).unwrap();
    let make_ty = |id: StructuralTypeId, shape: StructuralTypeShape| StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex(id.get() as u32),
        quotient_carrier: None,
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: vec![],
    };
    let bounded_ty = StructuralTypeId::new(1).unwrap();
    let shared_view_ty = StructuralTypeId::new(2).unwrap();
    let mut_view_ty = StructuralTypeId::new(3).unwrap();
    let holder_ty = StructuralTypeId::new(4).unwrap();
    let rows = vec![
        make_ty(
            bounded_ty,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity: 16 }),
        ),
        make_ty(
            shared_view_ty,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }),
        ),
        make_ty(
            mut_view_ty,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        ),
        make_ty(
            holder_ty,
            StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(10),
                        inline_carrier: None,
                        id: f(1),
                        identity: TerminalIdentityIndex(10),
                        field_type: StructuralFieldType::Structural(bounded_ty),
                        relevance: BindingRelevance::Relevant,
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(11),
                        inline_carrier: None,
                        id: f(2),
                        identity: TerminalIdentityIndex(11),
                        field_type: StructuralFieldType::Structural(shared_view_ty),
                        relevance: BindingRelevance::Relevant,
                        storage: None,
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let holder_words = (resolver.shape(holder_ty).unwrap().byte_size as usize).div_ceil(8);
    // p(1) = Holder (owned), p(2) = source literal view, p(3) = second literal view.
    let mut sel = Selector {
        machine: MachineId::new(1).unwrap(),
        resolver: Some(resolver),
        native_geometry: None,
        result_passing: AlphaResultPassing::NoneOrZeroSized,
        sret_slot: None,
        call_descriptor_base: 0,
        call_descriptor_count: 0,
        call_copy_base: 0,
        call_copy_words: 0,
        owned_binding_scratch_base: 0,
        owned_binding_scratch_words: 0,
        record_fields: vec![],
        sum_cases: vec![],
        code: vec![],
        next_label: 0,
        descriptors: &[],
        known_constants: &[],
        indirect_targets: vec![],
        uses_indirect_dispatch: false,
        places: vec![],
        values: Vec::new(),
    };
    sel.set_locals(vec![
        (p(1), 0),
        (p(2), holder_words),
        (p(3), holder_words + 4),
    ]);
    sel.set_place_types(vec![
        (p(1), holder_ty),
        (p(2), shared_view_ty),
        (p(3), shared_view_ty),
    ]);
    sel.set_byte_locals(vec![
        (p(2), LocalByteSequence::ViewSlot { writable: false }),
        (p(3), LocalByteSequence::ViewSlot { writable: false }),
    ]);
    sel.set_value_types(vec![(v(4), u8_closed)]);
    let owned_holder = StructuralArgument {
        place: p(1),
        access: StructuralAccess::Owned,
        path: vec![],
    };
    let shared_holder = StructuralArgument {
        place: p(1),
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };
    // Fail-closed: cannot write/store through SharedBorrow or write into immutable view field.
    assert!(
        sel.structural_byte_sequence_field_write(&shared_holder, Some(f(1)), &[], v(2), v(4))
            .is_err()
    );
    assert!(
        sel.structural_byte_sequence_field_write(&owned_holder, Some(f(2)), &[], v(2), v(4))
            .is_err()
    );
    assert!(
        sel.structural_byte_sequence_field_store(&shared_holder, f(1), p(2), v(1))
            .is_err()
    );
    assert!(
        sel.structural_byte_view_field_store(&shared_holder, Some(f(2)), &[], p(3))
            .is_err()
    );

    // Populate bounded field f(1) from literal "hello" (p(2)), overwrite byte 1 -> 'a',
    // and store view literal "world!" (p(3)) into view field f(2).
    sel.establish_byte_sequence_literal(p(2), b"hello").unwrap();
    sel.establish_byte_sequence_literal(p(3), b"world!")
        .unwrap();
    sel.structural_byte_sequence_field_store(&owned_holder, f(1), p(2), v(1))
        .unwrap();
    sel.structural_byte_sequence_field_write(&owned_holder, Some(f(1)), &[], v(2), v(4))
        .unwrap();
    sel.structural_byte_view_field_store(&owned_holder, Some(f(2)), &[], p(3))
        .unwrap();
    sel.structural_byte_sequence_field_length(&owned_holder, Some(f(1)), &[], v(5))
        .unwrap();
    sel.structural_byte_sequence_field_read(&owned_holder, Some(f(1)), &[], v(2), u8_closed, v(6))
        .unwrap();
    sel.structural_byte_sequence_field_length(&owned_holder, Some(f(2)), &[], v(7))
        .unwrap();
    sel.structural_byte_sequence_field_read(&owned_holder, Some(f(2)), &[], v(3), u8_closed, v(8))
        .unwrap();
    // ByteSequenceOperand::Field (holder.f2 == "world!") and projected ByteSequenceOperand::Whole (holder.f1 != "hello").
    let field_f2 = ByteSequenceOperand::Field {
        source: shared_holder.clone(),
        field: f(2),
        length: v(7),
    };
    let whole_p3 = ByteSequenceOperand::Whole {
        source: StructuralArgument {
            place: p(3),
            access: StructuralAccess::SharedBorrow,
            path: vec![],
        },
        length: v(7),
    };
    let projected_f1 = ByteSequenceOperand::Whole {
        source: StructuralArgument {
            place: p(1),
            access: StructuralAccess::SharedBorrow,
            path: vec![terminal_psi::StructuralPathSegment::Field(
                TerminalIdentityIndex(10),
            )],
        },
        length: v(5),
    };
    let whole_p2 = ByteSequenceOperand::Whole {
        source: StructuralArgument {
            place: p(2),
            access: StructuralAccess::SharedBorrow,
            path: vec![],
        },
        length: v(5),
    };
    sel.byte_sequence_equal(&field_f2, &whole_p3, v(9)).unwrap();
    sel.byte_sequence_equal(&projected_f1, &whole_p2, v(10))
        .unwrap();
    let inputs = [
        (v(1), 5),
        (v(2), 1),
        (v(3), 5),
        (v(4), u64::from(b'a')),
        (v(5), 0),
        (v(6), 0),
        (v(7), 0),
        (v(8), 0),
        (v(9), 0),
        (v(10), 0),
    ];
    let total_words = holder_words + 8;
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(5), total_words).unwrap(),
        5
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(6), total_words).unwrap(),
        u64::from(b'a')
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(7), total_words).unwrap(),
        6
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(8), total_words).unwrap(),
        u64::from(b'!')
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(9), total_words).unwrap(),
        1
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(10), total_words).unwrap(),
        0
    );
}

#[test]
fn indirect_dispatch_stub_routes_and_traps_on_alpha_vm() {
    use super::super::{Tape, indirect_dispatch_code};
    let targets: Vec<MachineId> = [2u64, 5, 7, 11, 13, 19, 23]
        .into_iter()
        .map(|raw| MachineId::new(raw).unwrap())
        .collect();
    let run_target = |query: u64| -> Result<u64, String> {
        let mut tape = Tape::default();
        let mut code = vec![
            Instruction::Imm(Fixed(16), 100),
            Instruction::Imm(AUXILIARY, query),
            Instruction::Call(Label::IndirectDispatch),
            Instruction::Halt(RESULT),
        ];
        for &target in &targets {
            code.extend([
                Instruction::Label(Label::Function(target)),
                Instruction::Imm(RESULT, target.get()),
                Instruction::Add(RESULT, Fixed(16)),
                Instruction::Return,
            ]);
        }
        code.extend(indirect_dispatch_code(&targets));
        tape.append(&code)?;
        let bytes = tape.finish()?;
        eval_alpha_tape(&bytes)
            .map(|(result, _)| result)
            .map_err(|()| "trapped".to_owned())
    };
    for &target in &targets {
        assert_eq!(run_target(target.get()).unwrap(), 100 + target.get());
    }
    for unknown in [0u64, 1, 6, 12, 24, u64::MAX] {
        assert!(
            run_target(unknown).is_err(),
            "expected trap for unknown target {unknown}"
        );
    }
}

#[test]
fn atomics_and_storage_location_execute_on_alpha_vm() {
    use semantic_vocabulary::{
        AtomicCellType, ClosedIntegerType, ClosedScalarType, ScalarType, StructuralTypeId,
    };
    use terminal_psi::{
        AtomicAccessEvent, AtomicReadModifyWrite, MemoryOrdering, StorageLocationQuery,
        StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let ty = |n: u64| StructuralTypeId::new(n).unwrap();
    let u64_closed = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let i32_closed = ClosedIntegerType::new(IntegerSign::Signed, 32).unwrap();
    let u64_scalar = ClosedScalarType::Integer(u64_closed);
    let addr_scalar = ClosedScalarType::Integer(ClosedIntegerType::address(64).unwrap());

    let decls = vec![
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(1),
            quotient_carrier: None,
            id: ty(1),
            identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::AtomicCell(
                AtomicCellType::from_scalar(ScalarType::Integer(u64_closed.as_checking())).unwrap(),
            ),
            requires: vec![],
            scalar_restriction: None,
        },
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(2),
            quotient_carrier: None,
            id: ty(2),
            identity: TerminalIdentityIndex(2),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::AtomicCell(
                AtomicCellType::from_scalar(ScalarType::Integer(i32_closed.as_checking())).unwrap(),
            ),
            requires: vec![],
            scalar_restriction: None,
        },
    ];
    let resolver = StructuralLayoutResolver::new(&decls).unwrap();
    let native_geometry =
        NativeGeometry::new(&decls, target::NativeTarget::alpha_bootstrap()).unwrap();

    let mut sel = Selector {
        machine: MachineId::new(1).unwrap(),
        descriptors: &[],
        known_constants: &[],
        resolver: Some(resolver),
        native_geometry: Some(native_geometry),
        result_passing: AlphaResultPassing::NoneOrZeroSized,
        sret_slot: None,
        call_descriptor_base: 0,
        call_descriptor_count: 0,
        call_copy_base: 0,
        call_copy_words: 0,
        owned_binding_scratch_base: 0,
        owned_binding_scratch_words: 0,
        record_fields: vec![],
        sum_cases: vec![],
        indirect_targets: vec![],
        uses_indirect_dispatch: false,
        code: vec![],
        next_label: 0,
        places: vec![],
        values: Vec::new(),
    };
    sel.set_locals(vec![(p(1), 0), (p(2), 1)]);
    sel.set_place_types(vec![(p(1), ty(1)), (p(2), ty(2))]);

    let loc1 = StructuralArgument {
        place: p(1),
        path: vec![],
        access: StructuralAccess::Owned,
    };
    let loc2 = StructuralArgument {
        place: p(2),
        path: vec![],
        access: StructuralAccess::Owned,
    };

    // Observe Address & Alignment of p(1).
    sel.observe_storage_location(
        StorageLocationQuery::Address,
        p(1),
        &[],
        &[],
        v(10),
        addr_scalar,
    )
    .unwrap();
    sel.observe_storage_location(
        StorageLocationQuery::Alignment,
        p(1),
        &[],
        &[],
        v(11),
        u64_scalar,
    )
    .unwrap();

    // Store 40 into AtomicU64, fetch_add 2 -> old 40, fetch_xor 0x0f -> old 42, now 37,
    // compare_exchange(37, 99) -> old 37, load -> 99.
    sel.atomic_access(
        &loc1,
        u64_closed,
        0,
        AtomicAccessEvent::Store {
            value: v(1),
            ordering: MemoryOrdering::Publish,
        },
        None,
        None,
    )
    .unwrap();
    sel.atomic_access(
        &loc1,
        u64_closed,
        0,
        AtomicAccessEvent::ReadModifyWrite {
            operation: AtomicReadModifyWrite::FetchAdd,
            operand: v(2),
            ordering: MemoryOrdering::ReceivePublish,
        },
        None,
        Some(v(12)),
    )
    .unwrap();
    sel.atomic_access(
        &loc1,
        u64_closed,
        0,
        AtomicAccessEvent::ReadModifyWrite {
            operation: AtomicReadModifyWrite::FetchXor,
            operand: v(3),
            ordering: MemoryOrdering::GlobalOrder,
        },
        None,
        Some(v(13)),
    )
    .unwrap();
    sel.atomic_access(
        &loc1,
        u64_closed,
        0,
        AtomicAccessEvent::CompareExchange {
            expected: v(4),
            replacement: v(5),
            success: MemoryOrdering::GlobalOrder,
            failure: MemoryOrdering::Receive,
        },
        None,
        Some(v(14)),
    )
    .unwrap();
    sel.atomic_access(
        &loc1,
        u64_closed,
        0,
        AtomicAccessEvent::Load {
            ordering: MemoryOrdering::Receive,
        },
        None,
        Some(v(15)),
    )
    .unwrap();

    // Signed i32 atomic: store -10, fetch_sub 5 -> old -10, load -> -15.
    sel.atomic_access(
        &loc2,
        i32_closed,
        0,
        AtomicAccessEvent::Store {
            value: v(6),
            ordering: MemoryOrdering::Publish,
        },
        None,
        None,
    )
    .unwrap();
    sel.atomic_access(
        &loc2,
        i32_closed,
        0,
        AtomicAccessEvent::ReadModifyWrite {
            operation: AtomicReadModifyWrite::FetchSub,
            operand: v(7),
            ordering: MemoryOrdering::ReceivePublish,
        },
        None,
        Some(v(16)),
    )
    .unwrap();
    sel.atomic_access(
        &loc2,
        i32_closed,
        0,
        AtomicAccessEvent::Load {
            ordering: MemoryOrdering::Receive,
        },
        None,
        Some(v(17)),
    )
    .unwrap();

    let inputs = [
        (v(1), 40u64),
        (v(2), 2u64),
        (v(3), 0x0fu64),
        (v(4), 37u64),
        (v(5), 99u64),
        (v(6), (-10i64) as u64),
        (v(7), 5u64),
        (v(10), 0),
        (v(11), 0),
        (v(12), 0),
        (v(13), 0),
        (v(14), 0),
        (v(15), 0),
        (v(16), 0),
        (v(17), 0),
    ];
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(10), 2).unwrap(),
        TEST_FRAME as u64
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(11), 2).unwrap(),
        8
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(12), 2).unwrap(),
        40
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(13), 2).unwrap(),
        42
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(14), 2).unwrap(),
        37
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(15), 2).unwrap(),
        99
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(16), 2).unwrap() as i64,
        -10
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(17), 2).unwrap() as i64,
        -15
    );
}

#[test]
fn raw_borrows_execute_on_alpha_vm() {
    use semantic_vocabulary::{ScalarType, StructuralTypeId};
    use terminal_psi::{
        StructuralAccess, StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    let v = |n| ValueId::new(n).unwrap();
    let p = |n| PlaceId::new(n).unwrap();
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let u32_closed = ClosedScalarType::try_from(u32_scalar).unwrap();
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let u32_ty = StructuralTypeId::new(1).unwrap();
    let u64_ty = StructuralTypeId::new(2).unwrap();
    let shared_u32_ref = StructuralTypeId::new(3).unwrap();
    let mut_u32_ref = StructuralTypeId::new(4).unwrap();
    let shared_u32_slice = StructuralTypeId::new(5).unwrap();
    let mut_u32_slice = StructuralTypeId::new(6).unwrap();

    let decl =
        |id: StructuralTypeId, raw: u32, shape: StructuralTypeShape| StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(raw),
            quotient_carrier: None,
            id,
            identity: TerminalIdentityIndex(raw),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: vec![],
        };
    let rows = vec![
        decl(u32_ty, 1, StructuralTypeShape::PrimitiveScalar(u32_scalar)),
        decl(u64_ty, 2, StructuralTypeShape::PrimitiveScalar(u64_scalar)),
        decl(
            shared_u32_ref,
            3,
            StructuralTypeShape::Reference {
                referent: u32_ty,
                access: StructuralAccess::SharedBorrow,
            },
        ),
        decl(
            mut_u32_ref,
            4,
            StructuralTypeShape::Reference {
                referent: u32_ty,
                access: StructuralAccess::MutableBorrow,
            },
        ),
        decl(
            shared_u32_slice,
            5,
            StructuralTypeShape::ElementView {
                element: u32_ty,
                access: Some(StructuralAccess::SharedBorrow),
            },
        ),
        decl(
            mut_u32_slice,
            6,
            StructuralTypeShape::ElementView {
                element: u32_ty,
                access: Some(StructuralAccess::MutableBorrow),
            },
        ),
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let shared_view = resolve_local_element_view(&resolver, shared_u32_slice).unwrap();
    let mut_view = resolve_local_element_view(&resolver, mut_u32_slice).unwrap();

    // 2. BorrowAt (scalar @u32 + slice @[u32]) and UpgradeMutability (scalar @u32 -> @mutable u32, slice @[u32] -> @mutable [u32]).
    let mut bsel = selector();
    bsel.resolver = Some(resolver);
    bsel.set_locals(vec![
        (p(1), 0), // backing 2x u32 (1 word)
        (p(2), 1), // shared @u32 (2 words: {addr, codec})
        (p(3), 3), // upgraded @mutable u32 (2 words)
        (p(4), 5), // shared @[u32] (2 words: {base, len})
        (p(5), 7), // upgraded @mutable [u32] (2 words)
    ]);
    bsel.set_place_types(vec![
        (p(1), u64_ty),
        (p(2), shared_u32_ref),
        (p(3), mut_u32_ref),
        (p(4), shared_u32_slice),
        (p(5), mut_u32_slice),
    ]);
    bsel.set_scalar_ref_descriptors(vec![p(2), p(3)]);
    bsel.set_readonly_param_places(vec![p(2)]);
    bsel.set_element_views(vec![(p(4), shared_view), (p(5), mut_view)]);
    bsel.set_value_types(vec![(v(2), u32_closed), (v(4), u32_closed)]);

    // Obtain address of p(1) into v(1).
    bsel.local_address(p(1)).unwrap();
    bsel.code.push(Instruction::Mov(Value(v(1)), SCRATCH));
    // BorrowAt shared @u32 at &p(1), upgrade to @mutable u32, write 999, read back via shared ref!
    bsel.borrow_at(p(2), v(1), None).unwrap();
    // Negative check: plain establish_reference from readonly shared borrow must still fail closed!
    assert!(
        bsel.establish_reference(p(3), p(2), &[], &[], false)
            .is_err()
    );
    bsel.upgrade_mutability(p(3), p(2), &[], &[]).unwrap();
    bsel.local_address(p(3)).unwrap();
    bsel.emit_store_encoded_scalar(Value(v(2)));
    bsel.local_address(p(2)).unwrap();
    bsel.emit_load_encoded_scalar(v(10));

    // BorrowAt shared @[u32] (len = 2 = v(3)) at &p(1), upgrade to @mutable [u32], write idx 1 = 555, read both!
    bsel.borrow_at(p(4), v(1), Some(v(3))).unwrap();
    bsel.upgrade_mutability(p(5), p(4), &[], &[]).unwrap();
    bsel.element_view_write(p(5), v(5), v(4)).unwrap();
    bsel.element_view_read(p(4), v(5), u32_closed, v(11))
        .unwrap();

    let borrow_inputs = [
        (v(1), 0),
        (v(2), 999u64),
        (v(3), 2u64),
        (v(4), 555u64),
        (v(5), 1u64),
        (v(10), 0),
        (v(11), 0),
    ];
    assert_eq!(
        eval_selected_with_locals(&bsel.code, &borrow_inputs, v(10), 10).unwrap(),
        999
    );
    assert_eq!(
        eval_selected_with_locals(&bsel.code, &borrow_inputs, v(11), 10).unwrap(),
        555
    );

    // 3. Structural record BorrowAt (@Record) + UpgradeMutability (@Record -> @mutable Record)
    // verifies that upgrading a local structural Reference copies its stored referent pointer.
    let rec_ty = StructuralTypeId::new(7).unwrap();
    let shared_rec_ref = StructuralTypeId::new(8).unwrap();
    let mut_rec_ref = StructuralTypeId::new(9).unwrap();
    let f1 = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
    let f2 = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
    let mut rec_rows = rows;
    rec_rows.extend([
        decl(
            rec_ty,
            7,
            StructuralTypeShape::Record {
                fields: vec![
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(70),
                        inline_carrier: None,
                        id: f1,
                        identity: TerminalIdentityIndex(70),
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::Scalar(u32_scalar),
                        storage: None,
                    },
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(71),
                        inline_carrier: None,
                        id: f2,
                        identity: TerminalIdentityIndex(71),
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::Scalar(u32_scalar),
                        storage: None,
                    },
                ],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        ),
        decl(
            shared_rec_ref,
            8,
            StructuralTypeShape::Reference {
                referent: rec_ty,
                access: StructuralAccess::SharedBorrow,
            },
        ),
        decl(
            mut_rec_ref,
            9,
            StructuralTypeShape::Reference {
                referent: rec_ty,
                access: StructuralAccess::MutableBorrow,
            },
        ),
    ]);
    let rec_resolver = StructuralLayoutResolver::new(&rec_rows).unwrap();
    let mut rsel = selector();
    rsel.resolver = Some(rec_resolver);
    rsel.set_locals(vec![
        (p(1), 0), // backing record (8 bytes = 1 word)
        (p(2), 1), // shared @Record (1 word pointer)
        (p(3), 2), // upgraded @mutable Record (1 word pointer)
    ]);
    rsel.set_place_types(vec![
        (p(1), rec_ty),
        (p(2), shared_rec_ref),
        (p(3), mut_rec_ref),
    ]);
    rsel.set_readonly_param_places(vec![p(2)]);
    rsel.set_value_types(vec![(v(2), u32_closed), (v(3), u32_closed)]);
    rsel.local_address(p(1)).unwrap();
    rsel.code.push(Instruction::Mov(Value(v(1)), SCRATCH));
    rsel.borrow_at(p(2), v(1), None).unwrap();
    // Plain establish_reference from readonly shared structural ref must fail closed.
    assert!(
        rsel.establish_reference(p(3), p(2), &[], &[], false)
            .is_err()
    );
    rsel.upgrade_mutability(p(3), p(2), &[], &[]).unwrap();
    // Write field f2 through upgraded @mutable Record via Referent path, then read through shared @Record!
    let f2_path = [
        terminal_psi::StructuralPathSegment::Referent,
        terminal_psi::StructuralPathSegment::Field(TerminalIdentityIndex(71)),
    ];
    rsel.store_local_projected_scalar(p(3), &f2_path, &[], v(2), 0, 4)
        .unwrap();
    rsel.read_local_projected_scalar(p(2), &f2_path, &[], u32_scalar, v(3))
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(
            &rsel.code,
            &[(v(1), 0), (v(2), 0xCAFE_1234), (v(3), 0)],
            v(3),
            4
        )
        .unwrap(),
        0xCAFE_1234
    );
}

#[test]
fn activation_claims_execute_on_alpha_vm() {
    use calling_conventions::{ConventionalSumCaseLayout, PackedFieldLayout, ValueShape};
    use semantic_vocabulary::{ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    let v = |n| ValueId::new(n).unwrap();
    let p = |n| PlaceId::new(n).unwrap();
    let c = |n| StructuralCaseId::new(n).unwrap();
    let f = |n| StructuralFieldId::new(n).unwrap();
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let i64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    let u32_closed = ClosedScalarType::try_from(u32_scalar).unwrap();
    let u64_closed = ClosedScalarType::try_from(u64_scalar).unwrap();
    let i64_closed = ClosedScalarType::try_from(i64_scalar).unwrap();

    let claim_ty = StructuralTypeId::new(1).unwrap();
    let result_ty = StructuralTypeId::new(2).unwrap();
    let established_case = c(10);
    let rejected_case = c(11);

    let decl =
        |id: StructuralTypeId, raw: u32, shape: StructuralTypeShape| StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(raw),
            quotient_carrier: None,
            id,
            identity: TerminalIdentityIndex(raw),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: vec![],
        };
    let rows = vec![
        decl(
            claim_ty,
            1,
            StructuralTypeShape::PrimitiveScalar(u64_scalar),
        ),
        decl(
            result_ty,
            2,
            StructuralTypeShape::Sum {
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: TerminalIdentityIndex(10),
                        id: established_case,
                        identity: TerminalIdentityIndex(10),
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: TerminalIdentityIndex(20),
                            inline_carrier: None,
                            id: f(20),
                            identity: TerminalIdentityIndex(20),
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Structural(claim_ty),
                            storage: None,
                        }],
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: TerminalIdentityIndex(11),
                        id: rejected_case,
                        identity: TerminalIdentityIndex(11),
                        fields: vec![],
                    },
                ],
            },
        ),
    ];

    let establish_layout = ConventionalSumLayout {
        shape: ValueShape::integer(24, 8),
        tag_byte_offset: 0,
        tag_shape: ValueShape::integer(4, 4),
        case_tag_values: None,
        common_fields: vec![],
        payload_byte_offset: 8,
        cases: vec![
            ConventionalSumCaseLayout {
                fields: vec![PackedFieldLayout {
                    shape: ValueShape::integer(16, 8),
                    byte_offset: 8,
                }],
            },
            ConventionalSumCaseLayout { fields: vec![] },
        ],
        discriminant: SumDiscriminantEncoding::Tagged,
    };

    // 1. EstablishActivationClaim: established (16 <= 32), boundary (32 <= 32),
    // rejected (40 > 32), and unsigned high-bit rejected ((1 << 63) + 16 > 32).
    for (committed_val, expected_tag) in [
        (16u64, 0u64),
        (32u64, 0u64),
        (40u64, 1u64),
        ((1u64 << 63) + 16, 1u64),
    ] {
        let mut sel = selector();
        sel.resolver = Some(StructuralLayoutResolver::new(&rows).unwrap());
        // total = 24 (sum) + 8 (backing len) + 32 (payload) = 64 bytes = 8 words.
        sel.set_locals(vec![(p(1), 0)]);
        sel.set_value_types(vec![(v(1), u64_closed), (v(2), u32_closed)]);

        // Pre-poison backing length and payload words to verify zero_local_words clears them.
        sel.code
            .push(Instruction::Imm(TEMP1, 0xDEAD_BEEF_CAFE_BABEu64));
        sel.store_place_u64(p(1), 24, TEMP1).unwrap();
        sel.store_place_u64(p(1), 32, TEMP1).unwrap();
        sel.store_place_u64(p(1), 40, TEMP1).unwrap();

        sel.establish_activation_claim(
            p(1),
            result_ty,
            32,
            v(1),
            established_case,
            rejected_case,
            &establish_layout,
        )
        .unwrap();

        sel.local_address(p(1)).unwrap();
        sel.code.push(Instruction::Mov(Value(v(3)), SCRATCH)); // &p(1)
        sel.load_le_bytes(v(2), 4, u32_closed).unwrap(); // tag
        sel.load_place_u64(p(1), 8, Value(v(4))).unwrap(); // data_ptr
        sel.load_place_u64(p(1), 16, Value(v(5))).unwrap(); // descriptor len
        sel.load_place_u64(p(1), 24, Value(v(6))).unwrap(); // backing len
        sel.load_place_u64(p(1), 32, Value(v(7))).unwrap(); // payload word 0
        sel.load_place_u64(p(1), 40, Value(v(8))).unwrap(); // payload word 1

        let inputs = [
            (v(1), committed_val),
            (v(2), 99),
            (v(3), 0),
            (v(4), 0),
            (v(5), 0),
            (v(6), 0),
            (v(7), 99),
            (v(8), 99),
        ];
        let base_addr = eval_selected_with_locals(&sel.code, &inputs, v(3), 8).unwrap();
        assert_eq!(
            eval_selected_with_locals(&sel.code, &inputs, v(2), 8).unwrap(),
            expected_tag,
            "unexpected tag for committed={committed_val}"
        );
        assert_eq!(
            eval_selected_with_locals(&sel.code, &inputs, v(4), 8).unwrap(),
            base_addr + 32
        );
        assert_eq!(
            eval_selected_with_locals(&sel.code, &inputs, v(5), 8).unwrap(),
            committed_val
        );
        assert_eq!(
            eval_selected_with_locals(&sel.code, &inputs, v(6), 8).unwrap(),
            committed_val
        );
        assert_eq!(
            eval_selected_with_locals(&sel.code, &inputs, v(7), 8).unwrap(),
            0
        );
        assert_eq!(
            eval_selected_with_locals(&sel.code, &inputs, v(8), 8).unwrap(),
            0
        );
    }

    // 2. Fail-closed validation for EstablishActivationClaim.
    let mut bad_sel = selector();
    bad_sel.resolver = Some(StructuralLayoutResolver::new(&rows).unwrap());
    bad_sel.set_locals(vec![(p(1), 0)]);
    bad_sel.set_value_types(vec![(v(1), i64_closed), (v(2), u64_closed)]);
    // Non-u64 committed value must be rejected.
    assert!(
        bad_sel
            .establish_activation_claim(
                p(1),
                result_ty,
                32,
                v(1),
                established_case,
                rejected_case,
                &establish_layout,
            )
            .is_err()
    );
    // Swapped cases must be rejected.
    assert!(
        bad_sel
            .establish_activation_claim(
                p(1),
                result_ty,
                32,
                v(2),
                rejected_case,
                established_case,
                &establish_layout,
            )
            .is_err()
    );
    // Non-4-byte tag layout must be rejected.
    let mut bad_tag_layout = establish_layout.clone();
    bad_tag_layout.tag_shape = ValueShape::integer(8, 8);
    assert!(
        bad_sel
            .establish_activation_claim(
                p(1),
                result_ty,
                32,
                v(2),
                established_case,
                rejected_case,
                &bad_tag_layout,
            )
            .is_err()
    );

    // 3. SplitActivationClaim and MergeActivationClaim copy (ptr, len) and set tag 0.
    let split_layout = ConventionalSumLayout {
        shape: ValueShape::integer(40, 8),
        tag_byte_offset: 0,
        tag_shape: ValueShape::integer(4, 4),
        case_tag_values: None,
        common_fields: vec![],
        payload_byte_offset: 8,
        cases: vec![
            ConventionalSumCaseLayout {
                fields: vec![
                    PackedFieldLayout {
                        shape: ValueShape::integer(16, 8),
                        byte_offset: 8,
                    },
                    PackedFieldLayout {
                        shape: ValueShape::integer(16, 8),
                        byte_offset: 24,
                    },
                ],
            },
            ConventionalSumCaseLayout { fields: vec![] },
        ],
        discriminant: SumDiscriminantEncoding::Tagged,
    };

    let mut dsel = selector();
    dsel.set_locals(vec![
        (p(1), 0), // source descriptor (2 words)
        (p(2), 2), // split result (5 words = 40 bytes)
        (p(3), 7), // merge result (3 words = 24 bytes)
    ]);
    dsel.store_place_u64(p(1), 0, Value(v(1))).unwrap();
    dsel.store_place_u64(p(1), 8, Value(v(2))).unwrap();
    dsel.divide_activation_claim(p(2), p(1), &split_layout, true)
        .unwrap();
    dsel.divide_activation_claim(p(3), p(1), &establish_layout, false)
        .unwrap();

    dsel.local_address(p(2)).unwrap();
    dsel.load_le_bytes(v(3), 4, u32_closed).unwrap(); // split tag
    dsel.load_place_u64(p(2), 8, Value(v(4))).unwrap(); // split left ptr
    dsel.load_place_u64(p(2), 16, Value(v(5))).unwrap(); // split left len
    dsel.load_place_u64(p(2), 24, Value(v(6))).unwrap(); // split right ptr
    dsel.load_place_u64(p(2), 32, Value(v(7))).unwrap(); // split right len
    dsel.local_address(p(3)).unwrap();
    dsel.load_le_bytes(v(8), 4, u32_closed).unwrap(); // merge tag
    dsel.load_place_u64(p(3), 8, Value(v(9))).unwrap(); // merge ptr
    dsel.load_place_u64(p(3), 16, Value(v(10))).unwrap(); // merge len

    let div_inputs = [
        (v(1), 0x1000_2000u64),
        (v(2), 64u64),
        (v(3), 9),
        (v(4), 0),
        (v(5), 0),
        (v(6), 0),
        (v(7), 0),
        (v(8), 9),
        (v(9), 0),
        (v(10), 0),
    ];
    assert_eq!(
        eval_selected_with_locals(&dsel.code, &div_inputs, v(3), 10).unwrap(),
        0
    );
    assert_eq!(
        eval_selected_with_locals(&dsel.code, &div_inputs, v(4), 10).unwrap(),
        0x1000_2000
    );
    assert_eq!(
        eval_selected_with_locals(&dsel.code, &div_inputs, v(5), 10).unwrap(),
        64
    );
    assert_eq!(
        eval_selected_with_locals(&dsel.code, &div_inputs, v(6), 10).unwrap(),
        0x1000_2000
    );
    assert_eq!(
        eval_selected_with_locals(&dsel.code, &div_inputs, v(7), 10).unwrap(),
        64
    );
    assert_eq!(
        eval_selected_with_locals(&dsel.code, &div_inputs, v(8), 10).unwrap(),
        0
    );
    assert_eq!(
        eval_selected_with_locals(&dsel.code, &div_inputs, v(9), 10).unwrap(),
        0x1000_2000
    );
    assert_eq!(
        eval_selected_with_locals(&dsel.code, &div_inputs, v(10), 10).unwrap(),
        64
    );

    // Fail-closed validation for divide_activation_claim.
    assert!(
        dsel.divide_activation_claim(p(2), p(1), &bad_tag_layout, true)
            .is_err()
    );
    let mut empty_fields_layout = establish_layout;
    empty_fields_layout.cases[0].fields.clear();
    assert!(
        dsel.divide_activation_claim(p(3), p(1), &empty_fields_layout, false)
            .is_err()
    );
}

#[test]
fn storage_and_access_references_execute_on_alpha_vm() {
    use abstract_operations::{
        AccessReferenceBacking, BorrowedExtentBacking, ResidentReferenceBacking,
    };
    use semantic_vocabulary::{
        ScalarType, StructuralDomainId, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        ArrayExtent, BindingRelevance, ReferenceStorageView, ResidentReferenceSource,
        StructuralAccess, StructuralArgument, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralPathSegment, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    let v = |n| ValueId::new(n).unwrap();
    let p = |n| PlaceId::new(n).unwrap();
    let f = |n| StructuralFieldId::new(n).unwrap();
    let d = |n| StructuralDomainId::new(n).unwrap();

    let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let i8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap());
    let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let i64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    let u8_closed = ClosedScalarType::try_from(u8_scalar).unwrap();
    let u32_closed = ClosedScalarType::try_from(u32_scalar).unwrap();
    let u64_closed = ClosedScalarType::try_from(u64_scalar).unwrap();
    let i64_closed = ClosedScalarType::try_from(i64_scalar).unwrap();

    let u8_ty = StructuralTypeId::new(1).unwrap();
    let i8_ty = StructuralTypeId::new(2).unwrap();
    let u32_ty = StructuralTypeId::new(3).unwrap();
    let bytes8_ty = StructuralTypeId::new(4).unwrap();
    let ref_u8_shared = StructuralTypeId::new(5).unwrap();
    let ref_i8_shared = StructuralTypeId::new(6).unwrap();
    let ref_u32_shared = StructuralTypeId::new(7).unwrap();
    let ref_u32_mut = StructuralTypeId::new(8).unwrap();
    let rec_ty = StructuralTypeId::new(9).unwrap();
    let ref_rec_shared = StructuralTypeId::new(10).unwrap();
    let ref_rec_mut = StructuralTypeId::new(11).unwrap();
    let owner_ty = StructuralTypeId::new(12).unwrap();

    let decl =
        |id: StructuralTypeId, raw: u32, shape: StructuralTypeShape| StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(raw),
            quotient_carrier: None,
            id,
            identity: TerminalIdentityIndex(raw),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: vec![],
        };
    let field = |raw: u32, scalar: ScalarType| StructuralFieldDeclaration {
        declaration_identity: TerminalIdentityIndex(raw),
        inline_carrier: None,
        id: f(u64::from(raw)),
        identity: TerminalIdentityIndex(raw),
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Scalar(scalar),
        storage: None,
    };
    let rows = vec![
        decl(u8_ty, 1, StructuralTypeShape::PrimitiveScalar(u8_scalar)),
        decl(i8_ty, 2, StructuralTypeShape::PrimitiveScalar(i8_scalar)),
        decl(u32_ty, 3, StructuralTypeShape::PrimitiveScalar(u32_scalar)),
        decl(
            bytes8_ty,
            4,
            StructuralTypeShape::FixedArray {
                element: u8_ty,
                length: ArrayExtent::Literal(8),
            },
        ),
        decl(
            ref_u8_shared,
            5,
            StructuralTypeShape::Reference {
                referent: u8_ty,
                access: StructuralAccess::SharedBorrow,
            },
        ),
        decl(
            ref_i8_shared,
            6,
            StructuralTypeShape::Reference {
                referent: i8_ty,
                access: StructuralAccess::SharedBorrow,
            },
        ),
        decl(
            ref_u32_shared,
            7,
            StructuralTypeShape::Reference {
                referent: u32_ty,
                access: StructuralAccess::SharedBorrow,
            },
        ),
        decl(
            ref_u32_mut,
            8,
            StructuralTypeShape::Reference {
                referent: u32_ty,
                access: StructuralAccess::MutableBorrow,
            },
        ),
        decl(
            rec_ty,
            9,
            StructuralTypeShape::Record {
                fields: vec![field(70, u32_scalar), field(71, u32_scalar)],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        decl(
            ref_rec_shared,
            10,
            StructuralTypeShape::Reference {
                referent: rec_ty,
                access: StructuralAccess::SharedBorrow,
            },
        ),
        decl(
            ref_rec_mut,
            11,
            StructuralTypeShape::Reference {
                referent: rec_ty,
                access: StructuralAccess::MutableBorrow,
            },
        ),
        decl(
            owner_ty,
            12,
            StructuralTypeShape::Record {
                fields: vec![field(80, u64_scalar), field(81, u64_scalar)],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];

    // 1. Storage-backed EstablishReference: byte-window @u32 at offset 4,
    // same-width @u8 -> @i8 reinterpretation (0xFE -> -2), and byte-window @Record.
    let mut ssel = selector();
    ssel.resolver = Some(StructuralLayoutResolver::new(&rows).unwrap());
    ssel.set_locals(vec![
        (p(1), 0), // [u8; 8] = 1 word (0x1234_5678_0000_00FE)
        (p(2), 1), // @u32 (2 words)
        (p(3), 3), // @u8 (2 words)
        (p(4), 5), // @i8 reinterpreted from @u8 (2 words)
        (p(5), 7), // @Record byte-window at offset 0 (1 word)
        (p(6), 8), // @mutable u32 for readonly fail-closed check (2 words)
    ]);
    ssel.set_place_types(vec![
        (p(1), bytes8_ty),
        (p(2), ref_u32_shared),
        (p(3), ref_u8_shared),
        (p(4), ref_i8_shared),
        (p(5), ref_rec_shared),
        (p(6), ref_u32_mut),
    ]);
    ssel.set_scalar_ref_descriptors(vec![p(2), p(3), p(4), p(6)]);
    ssel.set_value_types(vec![
        (v(1), u64_closed),
        (v(2), u64_closed),
        (v(3), i64_closed),
        (v(10), u32_closed),
        (v(11), u8_closed),
        (v(12), u32_closed),
    ]);

    // Seed p(1) with 0x1234_5678_0000_00FE (low byte 0xFE = -2 as i8, upper u32 = 0x1234_5678).
    ssel.code
        .push(Instruction::Imm(TEMP1, 0x1234_5678_0000_00FEu64));
    ssel.store_place_u64(p(1), 0, TEMP1).unwrap();

    // Byte-window recast @u32 at offset v(1) = 4.
    ssel.establish_storage_reference(
        p(2),
        p(1),
        &[],
        ReferenceStorageView {
            byte_offset: v(1),
            window_end: None,
            stored_scalar: None,
        },
        &[],
    )
    .unwrap();
    ssel.local_address(p(2)).unwrap();
    ssel.emit_load_encoded_scalar(v(10));

    // Local @u8 at offset 0 -> reinterpret via storage view as @i8 (same-width sign extension).
    ssel.establish_storage_reference(
        p(3),
        p(1),
        &[],
        ReferenceStorageView {
            byte_offset: v(2),
            window_end: None,
            stored_scalar: Some(u8_scalar),
        },
        &[],
    )
    .unwrap();
    ssel.establish_storage_reference(
        p(4),
        p(3),
        &[],
        ReferenceStorageView {
            byte_offset: v(2),
            window_end: None,
            stored_scalar: Some(u8_scalar),
        },
        &[],
    )
    .unwrap();
    ssel.local_address(p(4)).unwrap();
    ssel.emit_load_encoded_scalar(v(11));

    // Structural byte-window @Record at offset 0 -> read field 71 (+4) via Referent.
    ssel.establish_storage_reference(
        p(5),
        p(1),
        &[],
        ReferenceStorageView {
            byte_offset: v(2),
            window_end: None,
            stored_scalar: None,
        },
        &[],
    )
    .unwrap();
    ssel.read_local_projected_scalar(
        p(5),
        &[
            StructuralPathSegment::Referent,
            StructuralPathSegment::Field(TerminalIdentityIndex(71)),
        ],
        &[],
        u32_scalar,
        v(12),
    )
    .unwrap();

    let s_inputs = [
        (v(1), 4u64),
        (v(2), 0u64),
        (v(3), 0u64),
        (v(10), 0),
        (v(11), 0),
        (v(12), 0),
    ];
    assert_eq!(
        eval_selected_with_locals(&ssel.code, &s_inputs, v(10), 10).unwrap(),
        0x1234_5678
    );
    assert_eq!(
        eval_selected_with_locals(&ssel.code, &s_inputs, v(11), 10).unwrap(),
        (-2i64) as u64
    );
    assert_eq!(
        eval_selected_with_locals(&ssel.code, &s_inputs, v(12), 10).unwrap(),
        0x1234_5678
    );

    // Fail-closed: non-u64 byte_offset and readonly borrow escalation.
    assert!(
        ssel.establish_storage_reference(
            p(2),
            p(1),
            &[],
            ReferenceStorageView {
                byte_offset: v(3),
                window_end: None,
                stored_scalar: None,
            },
            &[],
        )
        .is_err()
    );
    ssel.set_readonly_param_places(vec![p(1)]);
    assert!(
        ssel.establish_storage_reference(
            p(6),
            p(1),
            &[],
            ReferenceStorageView {
                byte_offset: v(1),
                window_end: None,
                stored_scalar: None,
            },
            &[],
        )
        .is_err()
    );

    // 2. EstablishAccessReference: Resident structural (@mutable Record) and scalar (@u32),
    // plus BorrowedExtent / Owned / Shared->Mutable fail-closed checks.
    let mut asel = selector();
    asel.resolver = Some(StructuralLayoutResolver::new(&rows).unwrap());
    asel.set_locals(vec![
        (p(1), 0), // backing Record (1 word)
        (p(2), 1), // Resident owner { base @ +0, len @ +8 } (2 words)
        (p(3), 3), // @mutable Record from Resident (1 word)
        (p(4), 4), // @u32 from Resident (2 words)
    ]);
    asel.set_place_types(vec![
        (p(1), rec_ty),
        (p(2), owner_ty),
        (p(3), ref_rec_mut),
        (p(4), ref_u32_shared),
    ]);
    asel.set_scalar_ref_descriptors(vec![p(4)]);
    asel.set_value_types(vec![
        (v(1), u32_closed),
        (v(2), u32_closed),
        (v(3), u32_closed),
    ]);

    // Populate owner.base = &p(1), owner.len = 8.
    asel.local_address(p(1)).unwrap();
    asel.code.push(Instruction::Mov(TEMP1, SCRATCH));
    asel.store_place_u64(p(2), 0, TEMP1).unwrap();
    asel.code.push(Instruction::Imm(TEMP1, 8));
    asel.store_place_u64(p(2), 8, TEMP1).unwrap();

    let resident_backing = AccessReferenceBacking::Resident(ResidentReferenceBacking {
        owner: owner_ty,
        schema: rec_ty,
        carrier: rec_ty,
        roles: ResidentReferenceSource {
            base: f(80),
            length: f(81),
            granted: d(1),
            resident: d(2),
        },
        placement_commitment: [0; 32],
    });
    let mut_owner_arg = StructuralArgument {
        place: p(2),
        access: StructuralAccess::MutableBorrow,
        path: vec![],
    };
    let shared_owner_arg = StructuralArgument {
        place: p(2),
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };

    asel.establish_access_reference(p(3), &mut_owner_arg, &resident_backing, &[])
        .unwrap();
    // Write field 70 (+0) = 0xBEEF_4321 through the resident @mutable Record, then read
    // via resident @u32 (which points to +0) and directly via p(1).field(70)!
    asel.store_local_projected_scalar(
        p(3),
        &[
            StructuralPathSegment::Referent,
            StructuralPathSegment::Field(TerminalIdentityIndex(70)),
        ],
        &[],
        v(1),
        0,
        4,
    )
    .unwrap();
    asel.establish_access_reference(p(4), &shared_owner_arg, &resident_backing, &[])
        .unwrap();
    asel.local_address(p(4)).unwrap();
    asel.emit_load_encoded_scalar(v(2));
    asel.read_local_projected_scalar(
        p(1),
        &[StructuralPathSegment::Field(TerminalIdentityIndex(70))],
        &[],
        u32_scalar,
        v(3),
    )
    .unwrap();

    let a_inputs = [(v(1), 0xBEEF_4321u64), (v(2), 0), (v(3), 0)];
    assert_eq!(
        eval_selected_with_locals(&asel.code, &a_inputs, v(2), 6).unwrap(),
        0xBEEF_4321
    );
    assert_eq!(
        eval_selected_with_locals(&asel.code, &a_inputs, v(3), 6).unwrap(),
        0xBEEF_4321
    );

    // Fail-closed: BorrowedExtent, Owned source, and Shared->Mutable escalation.
    let borrowed_extent = AccessReferenceBacking::BorrowedExtent(BorrowedExtentBacking {
        owner: owner_ty,
        schema: rec_ty,
        carrier: rec_ty,
        base: f(80),
        length: f(81),
        granted: d(1),
        placement_commitment: [0; 32],
    });
    assert!(
        asel.establish_access_reference(p(3), &mut_owner_arg, &borrowed_extent, &[])
            .is_err()
    );
    assert!(
        asel.establish_access_reference(
            p(3),
            &StructuralArgument {
                place: p(2),
                access: StructuralAccess::Owned,
                path: vec![],
            },
            &resident_backing,
            &[],
        )
        .is_err()
    );
    assert!(
        asel.establish_access_reference(p(3), &shared_owner_arg, &resident_backing, &[])
            .is_err()
    );
}

#[test]
fn ieee_float_compare_classify_and_policy_execute_on_alpha_vm() {
    use calling_conventions::{ConventionalSumCaseLayout, PackedFieldLayout, ValueShape};
    use semantic_vocabulary::{
        IeeeFloatComparisonOperation as Rel, IeeeFloatFormat, StructuralTypeId,
    };
    use terminal_psi::FloatResultPolicy;

    let v = |n| ValueId::new(n).unwrap();
    let p = |n| PlaceId::new(n).unwrap();
    let f32_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let f64_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let u64_closed = ClosedScalarType::try_from(semantic_vocabulary::ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
    ))
    .unwrap();
    let class_ty = StructuralTypeId::new(1).unwrap();

    let class_layout = ConventionalSumLayout {
        shape: ValueShape::integer(8, 4),
        tag_byte_offset: 0,
        tag_shape: ValueShape::integer(4, 4),
        case_tag_values: None,
        common_fields: vec![],
        payload_byte_offset: 4,
        cases: vec![
            ConventionalSumCaseLayout { fields: vec![] },
            ConventionalSumCaseLayout {
                fields: vec![PackedFieldLayout {
                    shape: ValueShape::integer(1, 1),
                    byte_offset: 4,
                }],
            },
            ConventionalSumCaseLayout {
                fields: vec![PackedFieldLayout {
                    shape: ValueShape::integer(1, 1),
                    byte_offset: 4,
                }],
            },
            ConventionalSumCaseLayout {
                fields: vec![PackedFieldLayout {
                    shape: ValueShape::integer(1, 1),
                    byte_offset: 4,
                }],
            },
            ConventionalSumCaseLayout {
                fields: vec![PackedFieldLayout {
                    shape: ValueShape::integer(1, 1),
                    byte_offset: 4,
                }],
            },
        ],
        discriminant: SumDiscriminantEncoding::Tagged,
    };

    // 1. IeeeFloatCompare across all 6 relations for Binary32 (including dirty upper bits) and Binary64.
    let f32_samples: &[f32] = &[
        f32::NEG_INFINITY,
        -f32::MAX,
        -1.5,
        -f32::MIN_POSITIVE,
        -f32::from_bits(1),
        -0.0,
        0.0,
        f32::from_bits(1),
        f32::MIN_POSITIVE,
        1.5,
        f32::MAX,
        f32::INFINITY,
        f32::from_bits(0x7fc0_0001),
        f32::from_bits(0xffc0_0001),
    ];
    let rels = [
        Rel::Equal,
        Rel::NotEqual,
        Rel::Less,
        Rel::LessOrEqual,
        Rel::Greater,
        Rel::GreaterOrEqual,
    ];
    for rel in rels {
        let mut sel = selector();
        sel.set_value_types(vec![
            (v(1), f32_closed),
            (v(2), f32_closed),
            (v(3), ClosedScalarType::Boolean),
        ]);
        sel.ieee_float_compare(v(3), rel, IeeeFloatFormat::Binary32, v(1), v(2))
            .unwrap();
        for &a in f32_samples {
            for &b in f32_samples {
                let expected = u64::from(match rel {
                    Rel::Equal => a == b,
                    Rel::NotEqual => a != b,
                    Rel::Less => a < b,
                    Rel::LessOrEqual => a <= b,
                    Rel::Greater => a > b,
                    Rel::GreaterOrEqual => a >= b,
                });
                // Dirty upper 32 bits on `a` to verify Binary32 masking.
                let a_bits = (0xDEAD_BEEFu64 << 32) | u64::from(a.to_bits());
                let b_bits = u64::from(b.to_bits());
                let actual = eval_selected_with_locals(
                    &sel.code,
                    &[(v(1), a_bits), (v(2), b_bits), (v(3), 9)],
                    v(3),
                    1,
                )
                .unwrap();
                assert_eq!(actual, expected, "f32 {rel:?} mismatch for {a} vs {b}");
            }
        }
    }

    let f64_samples: &[f64] = &[
        f64::NEG_INFINITY,
        -f64::MAX,
        -1.5,
        -f64::MIN_POSITIVE,
        -f64::from_bits(1),
        -0.0,
        0.0,
        f64::from_bits(1),
        f64::MIN_POSITIVE,
        1.5,
        f64::MAX,
        f64::INFINITY,
        f64::from_bits(0x7ff8_0000_0000_0001),
        f64::from_bits(0xfff8_0000_0000_0001),
    ];
    for rel in rels {
        let mut sel = selector();
        sel.set_value_types(vec![
            (v(1), f64_closed),
            (v(2), f64_closed),
            (v(3), ClosedScalarType::Boolean),
        ]);
        sel.ieee_float_compare(v(3), rel, IeeeFloatFormat::Binary64, v(1), v(2))
            .unwrap();
        for &a in f64_samples {
            for &b in f64_samples {
                let expected = u64::from(match rel {
                    Rel::Equal => a == b,
                    Rel::NotEqual => a != b,
                    Rel::Less => a < b,
                    Rel::LessOrEqual => a <= b,
                    Rel::Greater => a > b,
                    Rel::GreaterOrEqual => a >= b,
                });
                let actual = eval_selected_with_locals(
                    &sel.code,
                    &[(v(1), a.to_bits()), (v(2), b.to_bits()), (v(3), 9)],
                    v(3),
                    1,
                )
                .unwrap();
                assert_eq!(actual, expected, "f64 {rel:?} mismatch for {a} vs {b}");
            }
        }
    }

    // 2. IeeeFloatClassify across all 5 classes + sign bit for Binary32 and Binary64.
    let f32_classify_cases: &[(u64, u64)] = &[
        (u64::from(0x7fc0_0001u32), 0), // +qNaN -> tag 0, no sign
        ((0xFFFF_FFFFu64 << 32) | u64::from(0xffc0_0001u32), 0), // -qNaN -> tag 0, no sign
        (u64::from(f32::INFINITY.to_bits()), 1), // +Inf -> tag 1, sign 0
        (u64::from(f32::NEG_INFINITY.to_bits()), 1 | (1 << 32)), // -Inf -> tag 1, sign 1
        (u64::from(1.5f32.to_bits()), 2), // +Normal -> tag 2, sign 0
        (u64::from((-f32::MIN_POSITIVE).to_bits()), 2 | (1 << 32)), // -min_normal -> tag 2, sign 1
        (u64::from(1u32), 3),           // +Subnormal -> tag 3, sign 0
        (u64::from(0x807f_ffffu32), 3 | (1 << 32)), // -max_subnormal -> tag 3, sign 1
        (u64::from(0.0f32.to_bits()), 4), // +0.0 -> tag 4, sign 0
        (u64::from((-0.0f32).to_bits()), 4 | (1 << 32)), // -0.0 -> tag 4, sign 1
    ];
    {
        let mut csel = selector();
        csel.set_locals(vec![(p(1), 0)]);
        csel.set_value_types(vec![(v(1), f32_closed)]);
        csel.ieee_float_classify(
            p(1),
            class_ty,
            IeeeFloatFormat::Binary32,
            v(1),
            &class_layout,
        )
        .unwrap();
        csel.load_place_u64(p(1), 0, Value(v(2))).unwrap();
        for &(bits, expected) in f32_classify_cases {
            assert_eq!(
                eval_selected_with_locals(&csel.code, &[(v(1), bits), (v(2), 99)], v(2), 2)
                    .unwrap(),
                expected,
                "f32 classify mismatch for bits={bits:#x}"
            );
        }
    }
    let f64_classify_cases: &[(u64, u64)] = &[
        (0x7ff8_0000_0000_0001, 0),
        (0xfff8_0000_0000_0001, 0),
        (f64::INFINITY.to_bits(), 1),
        (f64::NEG_INFINITY.to_bits(), 1 | (1 << 32)),
        (1.5f64.to_bits(), 2),
        ((-f64::MIN_POSITIVE).to_bits(), 2 | (1 << 32)),
        (1u64, 3),
        (0x800f_ffff_ffff_ffffu64, 3 | (1 << 32)),
        (0.0f64.to_bits(), 4),
        ((-0.0f64).to_bits(), 4 | (1 << 32)),
    ];
    {
        let mut csel = selector();
        csel.set_locals(vec![(p(1), 0)]);
        csel.set_value_types(vec![(v(1), f64_closed)]);
        csel.ieee_float_classify(
            p(1),
            class_ty,
            IeeeFloatFormat::Binary64,
            v(1),
            &class_layout,
        )
        .unwrap();
        csel.load_place_u64(p(1), 0, Value(v(2))).unwrap();
        for &(bits, expected) in f64_classify_cases {
            assert_eq!(
                eval_selected_with_locals(&csel.code, &[(v(1), bits), (v(2), 99)], v(2), 2)
                    .unwrap(),
                expected,
                "f64 classify mismatch for bits={bits:#x}"
            );
        }
    }

    // 3. FloatResultPolicy: Trapping and Saturating for Binary32 and Binary64.
    let trap_policy = FloatResultPolicy::Trapping { raw_result: v(1) };
    let sat_policy = FloatResultPolicy::Saturating {
        raw_result: v(1),
        eligible: v(2),
    };
    {
        let mut tsel = selector();
        tsel.set_value_types(vec![(v(1), f32_closed), (v(3), f32_closed)]);
        tsel.float_result_policy(v(3), IeeeFloatFormat::Binary32, trap_policy)
            .unwrap();
        // Finite f32 (with dirty upper bits) passes through masked.
        assert_eq!(
            eval_selected_with_locals(
                &tsel.code,
                &[
                    (v(1), (0xCAFEu64 << 32) | u64::from((-f32::MAX).to_bits())),
                    (v(3), 0)
                ],
                v(3),
                1
            )
            .unwrap(),
            u64::from((-f32::MAX).to_bits())
        );
        // +Inf, -Inf, and NaN trap.
        assert!(
            eval_selected_with_locals(
                &tsel.code,
                &[(v(1), u64::from(f32::INFINITY.to_bits())), (v(3), 0)],
                v(3),
                1
            )
            .is_err()
        );
        assert!(
            eval_selected_with_locals(
                &tsel.code,
                &[(v(1), u64::from(f32::NEG_INFINITY.to_bits())), (v(3), 0)],
                v(3),
                1
            )
            .is_err()
        );
        assert!(
            eval_selected_with_locals(
                &tsel.code,
                &[(v(1), u64::from(0x7fc0_0001u32)), (v(3), 0)],
                v(3),
                1
            )
            .is_err()
        );
    }
    {
        let mut ssel = selector();
        ssel.set_value_types(vec![
            (v(1), f64_closed),
            (v(2), ClosedScalarType::Boolean),
            (v(3), f64_closed),
        ]);
        ssel.float_result_policy(v(3), IeeeFloatFormat::Binary64, sat_policy)
            .unwrap();
        // eligible = 1: +/-Inf saturate to +/-f64::MAX; NaN & finite stay unchanged.
        assert_eq!(
            eval_selected_with_locals(
                &ssel.code,
                &[(v(1), f64::INFINITY.to_bits()), (v(2), 1), (v(3), 0)],
                v(3),
                1
            )
            .unwrap(),
            f64::MAX.to_bits()
        );
        assert_eq!(
            eval_selected_with_locals(
                &ssel.code,
                &[(v(1), f64::NEG_INFINITY.to_bits()), (v(2), 1), (v(3), 0)],
                v(3),
                1
            )
            .unwrap(),
            (-f64::MAX).to_bits()
        );
        assert_eq!(
            eval_selected_with_locals(
                &ssel.code,
                &[(v(1), 0x7ff8_0000_0000_0001), (v(2), 1), (v(3), 0)],
                v(3),
                1
            )
            .unwrap(),
            0x7ff8_0000_0000_0001
        );
        // eligible = 0: +/-Inf stay unchanged.
        assert_eq!(
            eval_selected_with_locals(
                &ssel.code,
                &[(v(1), f64::INFINITY.to_bits()), (v(2), 0), (v(3), 0)],
                v(3),
                1
            )
            .unwrap(),
            f64::INFINITY.to_bits()
        );
    }

    // 4. Fail-closed validation checks.
    let mut bad = selector();
    bad.set_locals(vec![(p(1), 0)]);
    bad.set_value_types(vec![
        (v(1), u64_closed),
        (v(2), f64_closed),
        (v(3), u64_closed),
    ]);
    assert!(
        bad.ieee_float_compare(v(3), Rel::Equal, IeeeFloatFormat::Binary64, v(1), v(2))
            .is_err()
    );
    assert!(
        bad.ieee_float_classify(
            p(1),
            class_ty,
            IeeeFloatFormat::Binary64,
            v(1),
            &class_layout
        )
        .is_err()
    );
    assert!(
        bad.float_result_policy(v(2), IeeeFloatFormat::Binary64, trap_policy)
            .is_err()
    );
    let mut bad_layout = class_layout;
    bad_layout.cases.pop();
    assert!(
        bad.ieee_float_classify(p(1), class_ty, IeeeFloatFormat::Binary64, v(2), &bad_layout)
            .is_err()
    );
}

#[test]
fn nearest_ieee_float_arithmetic_predicates_negate_minmax_compare_classify_on_alpha_vm() {
    use semantic_vocabulary::{IeeeFloatComparisonOperation as Rel, IeeeFloatFormat, ScalarType};
    use target_vocabulary::{
        IeeeFloatArithmeticOperation as Op, NearestIeeeFloatArithmeticRealization,
    };

    let v = |n| ValueId::new(n).unwrap();
    let f32_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let f64_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let u64_closed = ClosedScalarType::try_from(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
    ))
    .unwrap();
    let real = |format, operation| NearestIeeeFloatArithmeticRealization {
        operation,
        format,
        x86_scalar_fma: None,
    };

    let f32_samples: &[(u64, u32)] = &[
        (u64::from(0.0f32.to_bits()), 0.0f32.to_bits()),
        (
            (0xDEAD_BEEFu64 << 32) | u64::from((-0.0f32).to_bits()),
            (-0.0f32).to_bits(),
        ),
        (u64::from(1u32), 1u32),
        (
            (0x8000_0001u64 << 32) | u64::from(0x8000_0001u32),
            0x8000_0001u32,
        ),
        (u64::from(0x007f_ffffu32), 0x007f_ffffu32),
        (u64::from(0x807f_ffffu32), 0x807f_ffffu32),
        (
            u64::from(f32::MIN_POSITIVE.to_bits()),
            f32::MIN_POSITIVE.to_bits(),
        ),
        (
            u64::from((-f32::MIN_POSITIVE).to_bits()),
            (-f32::MIN_POSITIVE).to_bits(),
        ),
        (u64::from(1.5f32.to_bits()), 1.5f32.to_bits()),
        (u64::from((-2.5f32).to_bits()), (-2.5f32).to_bits()),
        (u64::from(f32::INFINITY.to_bits()), f32::INFINITY.to_bits()),
        (
            u64::from(f32::NEG_INFINITY.to_bits()),
            f32::NEG_INFINITY.to_bits(),
        ),
        (u64::from(0x7fc0_1234u32), 0x7fc0_1234u32),
        (
            (0xFFFF_FFFFu64 << 32) | u64::from(0xff80_0001u32),
            0xff80_0001u32,
        ),
    ];

    let f64_samples: &[u64] = &[
        0.0f64.to_bits(),
        (-0.0f64).to_bits(),
        1u64,
        0x8000_0000_0000_0001u64,
        0x000f_ffff_ffff_ffffu64,
        0x800f_ffff_ffff_ffffu64,
        f64::MIN_POSITIVE.to_bits(),
        (-f64::MIN_POSITIVE).to_bits(),
        1.5f64.to_bits(),
        (-2.5f64).to_bits(),
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        0x7ff8_0000_0000_1234u64,
        0xfff0_0000_0000_0001u64,
    ];

    // 1. Predicates: IsNan, IsInfinite, IsFinite, IsNormal, IsSubnormal.
    let predicates = [
        Op::IsNan,
        Op::IsInfinite,
        Op::IsFinite,
        Op::IsNormal,
        Op::IsSubnormal,
    ];
    for op in predicates {
        let mut s32 = selector();
        s32.set_value_types(vec![(v(1), f32_closed), (v(2), ClosedScalarType::Boolean)]);
        s32.nearest_ieee_float_arithmetic(v(2), real(IeeeFloatFormat::Binary32, op), &[v(1)])
            .unwrap();
        for &(raw, bits) in f32_samples {
            let x = f32::from_bits(bits);
            let expected = match op {
                Op::IsNan => x.is_nan(),
                Op::IsInfinite => x.is_infinite(),
                Op::IsFinite => x.is_finite(),
                Op::IsNormal => x.is_normal(),
                Op::IsSubnormal => x.is_subnormal(),
                Op::DirectedBinary { .. }
                | Op::DirectedSquareRoot { .. }
                | Op::DirectedFusedMultiplyAdd { .. }
                | Op::Add
                | Op::Subtract
                | Op::Multiply
                | Op::Divide
                | Op::Minimum
                | Op::Maximum
                | Op::Negate
                | Op::SquareRoot
                | Op::ConvertFormat
                | Op::FromInteger(_)
                | Op::TruncateToInteger { .. }
                | Op::MultiplyThenAdd
                | Op::FusedMultiplyAdd
                | Op::Classify
                | Op::Compare(_) => unreachable!(),
            };
            assert_eq!(
                eval_selected_with_locals(&s32.code, &[(v(1), raw), (v(2), 99)], v(2), 1).unwrap(),
                u64::from(expected),
                "f32 {op:?} mismatch for bits={bits:#x}"
            );
        }

        let mut s64 = selector();
        s64.set_value_types(vec![(v(1), f64_closed), (v(2), ClosedScalarType::Boolean)]);
        s64.nearest_ieee_float_arithmetic(v(2), real(IeeeFloatFormat::Binary64, op), &[v(1)])
            .unwrap();
        for &bits in f64_samples {
            let x = f64::from_bits(bits);
            let expected = match op {
                Op::IsNan => x.is_nan(),
                Op::IsInfinite => x.is_infinite(),
                Op::IsFinite => x.is_finite(),
                Op::IsNormal => x.is_normal(),
                Op::IsSubnormal => x.is_subnormal(),
                Op::DirectedBinary { .. }
                | Op::DirectedSquareRoot { .. }
                | Op::DirectedFusedMultiplyAdd { .. }
                | Op::Add
                | Op::Subtract
                | Op::Multiply
                | Op::Divide
                | Op::Minimum
                | Op::Maximum
                | Op::Negate
                | Op::SquareRoot
                | Op::ConvertFormat
                | Op::FromInteger(_)
                | Op::TruncateToInteger { .. }
                | Op::MultiplyThenAdd
                | Op::FusedMultiplyAdd
                | Op::Classify
                | Op::Compare(_) => unreachable!(),
            };
            assert_eq!(
                eval_selected_with_locals(&s64.code, &[(v(1), bits), (v(2), 99)], v(2), 1).unwrap(),
                u64::from(expected),
                "f64 {op:?} mismatch for bits={bits:#x}"
            );
        }
    }

    // 2. Negate (exact IEEE 754 bit-level sign flip, normalizes f32 upper bits).
    {
        let mut s32 = selector();
        s32.set_value_types(vec![(v(1), f32_closed), (v(2), f32_closed)]);
        s32.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary32, Op::Negate),
            &[v(1)],
        )
        .unwrap();
        for &(raw, bits) in f32_samples {
            assert_eq!(
                eval_selected_with_locals(&s32.code, &[(v(1), raw), (v(2), 0)], v(2), 1).unwrap(),
                u64::from(bits ^ 0x8000_0000u32),
                "f32 negate mismatch for bits={bits:#x}"
            );
        }

        let mut s64 = selector();
        s64.set_value_types(vec![(v(1), f64_closed), (v(2), f64_closed)]);
        s64.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary64, Op::Negate),
            &[v(1)],
        )
        .unwrap();
        for &bits in f64_samples {
            assert_eq!(
                eval_selected_with_locals(&s64.code, &[(v(1), bits), (v(2), 0)], v(2), 1).unwrap(),
                bits ^ (1u64 << 63),
                "f64 negate mismatch for bits={bits:#x}"
            );
        }
    }

    // 3. Minimum and Maximum (exact FloatSemantics::minimum / maximum across all 196 pairs).
    for op in [Op::Minimum, Op::Maximum] {
        let mut s32 = selector();
        s32.set_value_types(vec![
            (v(1), f32_closed),
            (v(2), f32_closed),
            (v(3), f32_closed),
        ]);
        s32.nearest_ieee_float_arithmetic(v(3), real(IeeeFloatFormat::Binary32, op), &[v(1), v(2)])
            .unwrap();
        for &(l_raw, l_bits) in f32_samples {
            for &(r_raw, r_bits) in f32_samples {
                let l = f32::from_bits(l_bits);
                let r = f32::from_bits(r_bits);
                let pick_left = if op == Op::Minimum { l < r } else { l > r };
                let expected = u64::from(if pick_left { l_bits } else { r_bits });
                assert_eq!(
                    eval_selected_with_locals(
                        &s32.code,
                        &[(v(1), l_raw), (v(2), r_raw), (v(3), 0)],
                        v(3),
                        1
                    )
                    .unwrap(),
                    expected,
                    "f32 {op:?} mismatch for ({l_bits:#x}, {r_bits:#x})"
                );
            }
        }

        let mut s64 = selector();
        s64.set_value_types(vec![
            (v(1), f64_closed),
            (v(2), f64_closed),
            (v(3), f64_closed),
        ]);
        s64.nearest_ieee_float_arithmetic(v(3), real(IeeeFloatFormat::Binary64, op), &[v(1), v(2)])
            .unwrap();
        for &l_bits in f64_samples {
            for &r_bits in f64_samples {
                let l = f64::from_bits(l_bits);
                let r = f64::from_bits(r_bits);
                let pick_left = if op == Op::Minimum { l < r } else { l > r };
                let expected = if pick_left { l_bits } else { r_bits };
                assert_eq!(
                    eval_selected_with_locals(
                        &s64.code,
                        &[(v(1), l_bits), (v(2), r_bits), (v(3), 0)],
                        v(3),
                        1
                    )
                    .unwrap(),
                    expected,
                    "f64 {op:?} mismatch for ({l_bits:#x}, {r_bits:#x})"
                );
            }
        }
    }

    // 4. Compare and Classify via NearestIeeeFloatArithmetic.
    {
        let mut sc = selector();
        sc.set_value_types(vec![
            (v(1), f64_closed),
            (v(2), f64_closed),
            (v(3), ClosedScalarType::Boolean),
        ]);
        sc.nearest_ieee_float_arithmetic(
            v(3),
            real(IeeeFloatFormat::Binary64, Op::Compare(Rel::Less)),
            &[v(1), v(2)],
        )
        .unwrap();
        assert_eq!(
            eval_selected_with_locals(
                &sc.code,
                &[
                    (v(1), (-2.5f64).to_bits()),
                    (v(2), 1.5f64.to_bits()),
                    (v(3), 0)
                ],
                v(3),
                1
            )
            .unwrap(),
            1
        );
        assert_eq!(
            eval_selected_with_locals(
                &sc.code,
                &[
                    (v(1), f64::NAN.to_bits()),
                    (v(2), 1.5f64.to_bits()),
                    (v(3), 9)
                ],
                v(3),
                1
            )
            .unwrap(),
            0
        );

        let mut sk = selector();
        sk.set_value_types(vec![(v(1), f32_closed), (v(2), u64_closed)]);
        sk.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary32, Op::Classify),
            &[v(1)],
        )
        .unwrap();
        assert_eq!(
            eval_selected_with_locals(
                &sk.code,
                &[
                    (v(1), (0xFFFFu64 << 32) | u64::from(0xffc0_0001u32)),
                    (v(2), 99)
                ],
                v(2),
                1
            )
            .unwrap(),
            0
        );
        assert_eq!(
            eval_selected_with_locals(
                &sk.code,
                &[(v(1), u64::from((-0.0f32).to_bits())), (v(2), 99)],
                v(2),
                1
            )
            .unwrap(),
            4 | (1 << 32)
        );
    }

    // 5. Fail-closed validation checks.
    let mut bad = selector();
    bad.set_value_types(vec![
        (v(1), u64_closed),
        (v(2), f64_closed),
        (v(3), f32_closed),
        (v(4), ClosedScalarType::Boolean),
    ]);
    // Wrong arity.
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(4),
            real(IeeeFloatFormat::Binary64, Op::IsNan),
            &[v(2), v(2)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary64, Op::Minimum),
            &[v(2)]
        )
        .is_err()
    );
    // Operand / result type mismatch.
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(4),
            real(IeeeFloatFormat::Binary64, Op::IsNan),
            &[v(1)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary64, Op::IsNan),
            &[v(2)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(3),
            real(IeeeFloatFormat::Binary64, Op::Negate),
            &[v(2)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(4),
            real(IeeeFloatFormat::Binary64, Op::Classify),
            &[v(2)]
        )
        .is_err()
    );
    // Wrong arity fails closed.
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary64, Op::FusedMultiplyAdd),
            &[v(2), v(2)]
        )
        .is_err()
    );
}

#[test]
fn ieee_float_convert_from_integer_and_truncate_execute_on_alpha_vm() {
    use semantic_vocabulary::{IeeeFloatFormat, ScalarType};
    use target_vocabulary::{
        IeeeFloatArithmeticOperation as Op, IeeeFloatIntegerCarrier as Carrier,
        IeeeFloatToIntegerDomain as Domain, NearestIeeeFloatArithmeticRealization,
    };

    let v = |n| ValueId::new(n).unwrap();
    let f32_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let f64_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let carrier_closed = |carrier: Carrier| {
        ClosedScalarType::try_from(ScalarType::Integer(carrier.integer_type())).unwrap()
    };
    let real = |format, operation| NearestIeeeFloatArithmeticRealization {
        operation,
        format,
        x86_scalar_fma: None,
    };

    // 1. ConvertFormat: f32 -> f64 (widening).
    let f32_to_f64_samples: &[(u64, u32)] = &[
        (u64::from(0.0f32.to_bits()), 0.0f32.to_bits()),
        (
            (0xDEAD_BEEFu64 << 32) | u64::from((-0.0f32).to_bits()),
            (-0.0f32).to_bits(),
        ),
        (u64::from(1u32), 1u32),
        (
            (0xCAFE_BABEu64 << 32) | u64::from(0x8000_0001u32),
            0x8000_0001u32,
        ),
        (u64::from(0x0040_0000u32), 0x0040_0000u32),
        (u64::from(0x007f_ffffu32), 0x007f_ffffu32),
        (u64::from(0x807f_ffffu32), 0x807f_ffffu32),
        (
            u64::from(f32::MIN_POSITIVE.to_bits()),
            f32::MIN_POSITIVE.to_bits(),
        ),
        (
            u64::from((-f32::MIN_POSITIVE).to_bits()),
            (-f32::MIN_POSITIVE).to_bits(),
        ),
        (u64::from(1.5f32.to_bits()), 1.5f32.to_bits()),
        (u64::from((-3.25f32).to_bits()), (-3.25f32).to_bits()),
        (u64::from(f32::MAX.to_bits()), f32::MAX.to_bits()),
        (u64::from((-f32::MAX).to_bits()), (-f32::MAX).to_bits()),
        (u64::from(f32::INFINITY.to_bits()), f32::INFINITY.to_bits()),
        (
            u64::from(f32::NEG_INFINITY.to_bits()),
            f32::NEG_INFINITY.to_bits(),
        ),
        (u64::from(0x7fc0_1234u32), 0x7fc0_1234u32),
        (u64::from(0xff80_0001u32), 0xff80_0001u32),
    ];
    {
        let mut s = selector();
        s.set_value_types(vec![(v(1), f32_closed), (v(2), f64_closed)]);
        s.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary64, Op::ConvertFormat),
            &[v(1)],
        )
        .unwrap();
        for &(raw, bits) in f32_to_f64_samples {
            let actual =
                eval_selected_with_locals(&s.code, &[(v(1), raw), (v(2), 0)], v(2), 1).unwrap();
            let f = f32::from_bits(bits);
            if f.is_nan() {
                assert!(
                    f64::from_bits(actual).is_nan(),
                    "f32->f64 NaN lost for {bits:#x}"
                );
            } else {
                assert_eq!(
                    actual,
                    (f as f64).to_bits(),
                    "f32->f64 mismatch for {bits:#x}"
                );
            }
        }
    }

    // 2. ConvertFormat: f64 -> f32 (narrowing with round-to-nearest-even, subnormal & Inf carries).
    let f64_to_f32_samples: &[u64] = &[
        0.0f64.to_bits(),
        (-0.0f64).to_bits(),
        1u64,                     // f64 subnormal -> +0.0f32
        0x8000_0000_0000_0001u64, // -f64 subnormal -> -0.0f32
        0x368f_ffff_ffff_ffffu64, // just below 2^-150 -> +0.0f32
        0x3690_0000_0000_0000u64, // exact 2^-150 tie to even 0 -> +0.0f32
        0x3690_0000_0000_0001u64, // just above 2^-150 -> +min subnormal (1)
        0xb690_0000_0000_0001u64, // negative just above 2^-150 -> -min subnormal
        0x36a8_0000_0000_0000u64, // 1.5 * 2^-149 tie to even 2 -> 0x0000_0002
        0x36b4_0000_0000_0000u64, // 2.5 * 2^-149 tie to even 2 -> 0x0000_0002
        0x36bc_0000_0000_0000u64, // 3.5 * 2^-149 tie to even 4 -> 0x0000_0004
        0x380f_ffff_dfff_ffffu64, // subnormal just below max_subnormal tie
        0x380f_ffff_e000_0000u64, // subnormal tie to min_normal (0x0080_0000)
        0xb80f_ffff_e000_0000u64, // negative subnormal tie to -min_normal
        (f32::MIN_POSITIVE as f64).to_bits(),
        0x3ff0_0000_1000_0000u64, // 1.0 + 0.5 ulp (even LSB -> stays 1.0)
        0x3ff0_0000_1000_0001u64, // 1.0 + >0.5 ulp -> rounds up
        0x3ff0_0000_3000_0000u64, // (1.0 + 1 ulp) + 0.5 ulp (odd LSB -> rounds up)
        0x47ef_ffff_e000_0000u64, // f32::MAX exact
        0x47ef_ffff_efff_ffffu64, // just below f32::MAX + 0.5 ulp -> f32::MAX
        0x47ef_ffff_f000_0000u64, // f32::MAX + 0.5 ulp (odd LSB) -> +Inf!
        0xc7ef_ffff_f000_0000u64, // -f32::MAX - 0.5 ulp -> -Inf!
        f64::MAX.to_bits(),
        (-f64::MAX).to_bits(),
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        0x7ff8_0000_0000_1234u64,
        0xfff0_0000_0000_0001u64,
    ];
    {
        let mut s = selector();
        s.set_value_types(vec![(v(1), f64_closed), (v(2), f32_closed)]);
        s.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary32, Op::ConvertFormat),
            &[v(1)],
        )
        .unwrap();
        for &bits in f64_to_f32_samples {
            let actual =
                eval_selected_with_locals(&s.code, &[(v(1), bits), (v(2), 0)], v(2), 1).unwrap();
            let d = f64::from_bits(bits);
            if d.is_nan() {
                assert!(actual < (1u64 << 32) && f32::from_bits(actual as u32).is_nan());
            } else {
                assert_eq!(
                    actual,
                    u64::from((d as f32).to_bits()),
                    "f64->f32 mismatch for {bits:#x}"
                );
            }
        }
    }

    // 3. FromInteger across all 8 integer carriers -> f32 and f64.
    let i8_vals: &[i64] = &[i8::MIN as i64, -1, 0, 1, 42, i8::MAX as i64];
    let i16_vals: &[i64] = &[i16::MIN as i64, -1025, -1, 0, 1, i16::MAX as i64];
    let i32_vals: &[i64] = &[
        i32::MIN as i64,
        -16_777_219, // tie to even -16_777_220 in f32
        -16_777_217, // tie to even -16_777_216 in f32
        -16_777_216,
        -1,
        0,
        1,
        16_777_216,
        16_777_217, // tie to even 16_777_216 in f32
        16_777_219, // tie to even 16_777_220 in f32
        i32::MAX as i64,
    ];
    let i64_vals: &[i64] = &[
        i64::MIN,
        i64::MIN + 1,
        -(1i64 << 53) - 3, // odd tie in f64
        -(1i64 << 53) - 1, // even tie in f64
        -(1i64 << 53),
        -16_777_217,
        -1,
        0,
        1,
        3,
        16_777_217,
        (1i64 << 53),
        (1i64 << 53) + 1, // tie to even 2^53 in f64
        (1i64 << 53) + 3, // tie to even 2^53 + 4 in f64
        i64::MAX - 1024,
        i64::MAX,
    ];
    let u8_vals: &[u64] = &[0, 1, 127, 128, 255];
    let u16_vals: &[u64] = &[0, 1, 32768, 65535];
    let u32_vals: &[u64] = &[0, 1, 16_777_216, 16_777_217, 16_777_219, u32::MAX as u64];
    let u64_vals: &[u64] = &[
        0,
        1,
        16_777_217,
        (1u64 << 53) + 1,
        (1u64 << 53) + 3,
        (1u64 << 63) - 1,
        1u64 << 63,
        (1u64 << 63) + 1024,         // f64 tie to even 2^63
        (1u64 << 63) + 1025,         // f64 rounds up
        (1u64 << 63) + 3072,         // f64 tie to even 2^63 + 4096
        (1u64 << 63) + (1u64 << 39), // f32 tie to even 2^63
        (1u64 << 63) + (3u64 << 39), // f32 tie to even 2^63 + 2^41
        u64::MAX,
    ];
    for carrier in Carrier::ALL {
        let src_ty = carrier_closed(carrier);
        for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
            let mut s = selector();
            s.set_value_types(vec![
                (v(1), src_ty),
                (v(2), ClosedScalarType::IeeeFloat(format)),
            ]);
            s.nearest_ieee_float_arithmetic(v(2), real(format, Op::FromInteger(carrier)), &[v(1)])
                .unwrap();
            if carrier.is_signed() {
                let vals = match carrier {
                    Carrier::I8 => i8_vals,
                    Carrier::I16 => i16_vals,
                    Carrier::I32 => i32_vals,
                    Carrier::I64 => i64_vals,
                    Carrier::U32 | Carrier::U8 | Carrier::U16 | Carrier::U64 => unreachable!(),
                };
                for &x in vals {
                    let expected = match format {
                        IeeeFloatFormat::Binary32 => u64::from((x as f32).to_bits()),
                        IeeeFloatFormat::Binary64 => (x as f64).to_bits(),
                    };
                    assert_eq!(
                        eval_selected_with_locals(&s.code, &[(v(1), x as u64), (v(2), 0)], v(2), 1)
                            .unwrap(),
                        expected,
                        "FromInteger({carrier:?}) -> {format:?} mismatch for {x}"
                    );
                }
            } else {
                let vals = match carrier {
                    Carrier::U8 => u8_vals,
                    Carrier::U16 => u16_vals,
                    Carrier::U32 => u32_vals,
                    Carrier::U64 => u64_vals,
                    Carrier::I32 | Carrier::I64 | Carrier::I8 | Carrier::I16 => unreachable!(),
                };
                for &x in vals {
                    let expected = match format {
                        IeeeFloatFormat::Binary32 => u64::from((x as f32).to_bits()),
                        IeeeFloatFormat::Binary64 => (x as f64).to_bits(),
                    };
                    assert_eq!(
                        eval_selected_with_locals(&s.code, &[(v(1), x), (v(2), 0)], v(2), 1)
                            .unwrap(),
                        expected,
                        "FromInteger({carrier:?}) -> {format:?} mismatch for {x}"
                    );
                }
            }
        }
    }

    // 4. TruncateToInteger across all 8 carriers x f32/f64 x Exact/Trapping/Saturating.
    let trunc_f64_samples: &[f64] = &[
        0.0,
        -0.0,
        0.5,
        -0.5,
        -0.999_999_999_999_999_9,
        -1.0,
        1.75,
        -1.75,
        127.999_9,
        128.0,
        -128.0,
        -128.999_9,
        -129.0,
        255.999_9,
        256.0,
        32_767.9,
        32_768.0,
        -32_768.9,
        -32_769.0,
        65_535.9,
        65_536.0,
        2_147_483_647.9,
        2_147_483_648.0,
        -2_147_483_648.999_9,
        -2_147_483_649.0,
        4_294_967_295.9,
        4_294_967_296.0,
        9_223_372_036_854_774_784.0,  // 2^63 - 1024
        9_223_372_036_854_775_808.0,  // +2^63
        -9_223_372_036_854_775_808.0, // -2^63 exact
        -9_223_372_036_854_777_856.0, // next f64 below -2^63
        18_446_744_073_709_549_568.0, // 2^64 - 2048
        18_446_744_073_709_551_616.0, // +2^64
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
    ];
    let trunc_f32_samples: &[f32] = &[
        0.0,
        -0.0,
        -0.999_999_94,
        -1.0,
        127.9,
        128.0,
        -128.5,
        -129.0,
        255.9,
        256.0,
        -32_768.75,
        -32_769.0,
        -2_147_483_648.0,
        -2_147_483_904.0,
        2_147_483_520.0,
        2_147_483_648.0,
        4_294_967_040.0,
        4_294_967_296.0,
        -9_223_372_036_854_775_808.0,
        -9_223_373_136_366_403_584.0,
        9_223_371_487_098_961_920.0,
        9_223_372_036_854_775_808.0,
        18_446_742_974_197_923_840.0,
        18_446_744_073_709_551_616.0,
        f32::INFINITY,
        f32::NEG_INFINITY,
        f32::NAN,
    ];

    let expected_trunc = |x: f64, carrier: Carrier, domain: Domain| -> Option<u64> {
        let bits = carrier.bits();
        let signed = carrier.is_signed();
        let min_i128: i128 = if signed { -(1i128 << (bits - 1)) } else { 0 };
        let max_i128: i128 = if signed {
            (1i128 << (bits - 1)) - 1
        } else {
            (1i128 << bits) - 1
        };
        let min_u64: u64 = min_i128 as i64 as u64;
        let max_u64: u64 = max_i128 as u64;
        if x.is_nan() {
            return (domain == Domain::Saturating).then_some(0);
        }
        if x.is_infinite() {
            return (domain == Domain::Saturating).then_some(if x.is_sign_negative() {
                min_u64
            } else {
                max_u64
            });
        }
        let t = x.trunc();
        if t < (min_i128 as f64) {
            return (domain == Domain::Saturating).then_some(min_u64);
        }
        // Notice: `max_i128 as f64` rounds UP to 2^(bits-1) or 2^bits for 64-bit;
        // compare strictly against `max_i128 + 1` which IS an exact power of two!
        let upper_excl = (max_i128 + 1) as f64;
        if t >= upper_excl {
            return (domain == Domain::Saturating).then_some(max_u64);
        }
        let val = t as i128;
        Some(if signed {
            (val as i64) as u64
        } else {
            val as u64
        })
    };

    for carrier in Carrier::ALL {
        let dst_ty = carrier_closed(carrier);
        for domain in [Domain::Exact, Domain::Trapping, Domain::Saturating] {
            let mut s64 = selector();
            s64.set_value_types(vec![(v(1), f64_closed), (v(2), dst_ty)]);
            s64.nearest_ieee_float_arithmetic(
                v(2),
                real(
                    IeeeFloatFormat::Binary64,
                    Op::TruncateToInteger {
                        target: carrier,
                        domain,
                    },
                ),
                &[v(1)],
            )
            .unwrap();
            for &x in trunc_f64_samples {
                let res = eval_selected_with_locals(
                    &s64.code,
                    &[(v(1), x.to_bits()), (v(2), 99)],
                    v(2),
                    1,
                );
                match expected_trunc(x, carrier, domain) {
                    Some(exp) => assert_eq!(
                        res.unwrap(),
                        exp,
                        "f64 trunc->{carrier:?} ({domain:?}) mismatch for {x}"
                    ),
                    None => assert!(
                        res.is_err(),
                        "f64 trunc->{carrier:?} ({domain:?}) should trap for {x}, got {res:?}"
                    ),
                }
            }

            let mut s32 = selector();
            s32.set_value_types(vec![(v(1), f32_closed), (v(2), dst_ty)]);
            s32.nearest_ieee_float_arithmetic(
                v(2),
                real(
                    IeeeFloatFormat::Binary32,
                    Op::TruncateToInteger {
                        target: carrier,
                        domain,
                    },
                ),
                &[v(1)],
            )
            .unwrap();
            for &x in trunc_f32_samples {
                let raw = (0xABCDu64 << 32) | u64::from(x.to_bits());
                let res = eval_selected_with_locals(&s32.code, &[(v(1), raw), (v(2), 99)], v(2), 1);
                match expected_trunc(x as f64, carrier, domain) {
                    Some(exp) => assert_eq!(
                        res.unwrap(),
                        exp,
                        "f32 trunc->{carrier:?} ({domain:?}) mismatch for {x}"
                    ),
                    None => assert!(
                        res.is_err(),
                        "f32 trunc->{carrier:?} ({domain:?}) should trap for {x}, got {res:?}"
                    ),
                }
            }
        }
    }

    // 5. Fail-closed type & arity checks for ConvertFormat, FromInteger, TruncateToInteger.
    let mut bad = selector();
    bad.set_value_types(vec![
        (v(1), f32_closed),
        (v(2), f64_closed),
        (v(3), carrier_closed(Carrier::I32)),
        (v(4), carrier_closed(Carrier::U32)),
    ]);
    // ConvertFormat source/result mismatch.
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary64, Op::ConvertFormat),
            &[v(2)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(1),
            real(IeeeFloatFormat::Binary64, Op::ConvertFormat),
            &[v(1)]
        )
        .is_err()
    );
    // FromInteger carrier mismatch.
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary64, Op::FromInteger(Carrier::I32)),
            &[v(4)]
        )
        .is_err()
    );
    // TruncateToInteger target mismatch.
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(3),
            real(
                IeeeFloatFormat::Binary64,
                Op::TruncateToInteger {
                    target: Carrier::U32,
                    domain: Domain::Saturating,
                }
            ),
            &[v(2)]
        )
        .is_err()
    );
}

#[test]
fn ieee_float_add_and_subtract_execute_on_alpha_vm() {
    use semantic_vocabulary::IeeeFloatFormat;
    use target_vocabulary::{
        IeeeFloatArithmeticOperation as Op, NearestIeeeFloatArithmeticRealization,
    };

    let v = |n| ValueId::new(n).unwrap();
    let f32_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let f64_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let real = |format, operation| NearestIeeeFloatArithmeticRealization {
        operation,
        format,
        x86_scalar_fma: None,
    };

    // 22 tricky f32 values covering signed zeros, dirty upper bits, min/max subnormals,
    // min/2*min normals, 1.0, 1.0+1ulp, 0.5ulp, 0.25ulp, tiny sticky bits, f32::MAX,
    // f32::MAX half-ulp overflow boundary, +/-Inf, and qNaN/sNaN -> 484 pairs x 2 ops = 968 runs.
    let f32_samples: &[(u64, u32)] = &[
        (u64::from(0.0f32.to_bits()), 0.0f32.to_bits()),
        (
            (0xDEAD_BEEFu64 << 32) | u64::from((-0.0f32).to_bits()),
            (-0.0f32).to_bits(),
        ),
        (u64::from(1u32), 1u32),
        (u64::from(0x8000_0001u32), 0x8000_0001u32),
        (u64::from(0x007f_ffffu32), 0x007f_ffffu32),
        (u64::from(0x807f_ffffu32), 0x807f_ffffu32),
        (
            u64::from(f32::MIN_POSITIVE.to_bits()),
            f32::MIN_POSITIVE.to_bits(),
        ),
        (
            u64::from((-f32::MIN_POSITIVE).to_bits()),
            (-f32::MIN_POSITIVE).to_bits(),
        ),
        (
            u64::from((2.0f32 * f32::MIN_POSITIVE).to_bits()),
            (2.0f32 * f32::MIN_POSITIVE).to_bits(),
        ),
        (u64::from(1.0f32.to_bits()), 1.0f32.to_bits()),
        (u64::from((-1.0f32).to_bits()), (-1.0f32).to_bits()),
        (u64::from(0x3f80_0001u32), 0x3f80_0001u32), // 1.0 + 1 ulp (odd LSB)
        (u64::from(0x3380_0000u32), 0x3380_0000u32), // 2^-24 (0.5 ulp at 1.0)
        (u64::from(0x3380_0001u32), 0x3380_0001u32), // 2^-24 + tiny sticky
        (u64::from(0x3300_0000u32), 0x3300_0000u32), // 2^-25 (0.25 ulp at 1.0)
        (u64::from(0xb300_0000u32), 0xb300_0000u32), // -2^-25
        (u64::from(1.5e-30f32.to_bits()), 1.5e-30f32.to_bits()), // far sticky bit
        (u64::from(f32::MAX.to_bits()), f32::MAX.to_bits()),
        (u64::from((-f32::MAX).to_bits()), (-f32::MAX).to_bits()),
        (u64::from(0x7380_0000u32), 0x7380_0000u32), // 2^104 = 0.5 ulp at f32::MAX (overflows!)
        (u64::from(f32::INFINITY.to_bits()), f32::INFINITY.to_bits()),
        (
            u64::from(f32::NEG_INFINITY.to_bits()),
            f32::NEG_INFINITY.to_bits(),
        ),
        (u64::from(0x7fc0_0001u32), 0x7fc0_0001u32),
        (
            (0xFFFF_FFFFu64 << 32) | u64::from(0xff80_0001u32),
            0xff80_0001u32,
        ),
    ];

    // 24 tricky f64 values covering the exact same boundaries in binary64 -> 576 pairs x 2 ops = 1,152 runs.
    let f64_samples: &[u64] = &[
        0.0f64.to_bits(),
        (-0.0f64).to_bits(),
        1u64,
        0x8000_0000_0000_0001u64,
        0x000f_ffff_ffff_ffffu64,
        0x800f_ffff_ffff_ffffu64,
        f64::MIN_POSITIVE.to_bits(),
        (-f64::MIN_POSITIVE).to_bits(),
        (2.0f64 * f64::MIN_POSITIVE).to_bits(),
        1.0f64.to_bits(),
        (-1.0f64).to_bits(),
        0x3ff0_0000_0000_0001u64, // 1.0 + 1 ulp (odd LSB)
        0x3ca0_0000_0000_0000u64, // 2^-53 (0.5 ulp at 1.0)
        0x3ca0_0000_0000_0001u64, // 2^-53 + tiny sticky
        0x3c90_0000_0000_0000u64, // 2^-54 (0.25 ulp at 1.0)
        0xbc90_0000_0000_0000u64, // -2^-54
        1.0e-100f64.to_bits(),    // far sticky bit
        f64::MAX.to_bits(),
        (-f64::MAX).to_bits(),
        0x7ca0_0000_0000_0000u64, // 2^970 = 0.5 ulp at f64::MAX (overflows!)
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        0x7ff8_0000_0000_0001u64,
        0xfff0_0000_0000_0001u64,
    ];

    for op in [Op::Add, Op::Subtract] {
        let mut s32 = selector();
        s32.set_value_types(vec![
            (v(1), f32_closed),
            (v(2), f32_closed),
            (v(3), f32_closed),
        ]);
        s32.nearest_ieee_float_arithmetic(v(3), real(IeeeFloatFormat::Binary32, op), &[v(1), v(2)])
            .unwrap();
        for &(l_raw, l_bits) in f32_samples {
            for &(r_raw, r_bits) in f32_samples {
                let actual = eval_selected_with_locals(
                    &s32.code,
                    &[(v(1), l_raw), (v(2), r_raw), (v(3), 0)],
                    v(3),
                    1,
                )
                .unwrap();
                let l = f32::from_bits(l_bits);
                let r = f32::from_bits(r_bits);
                let expected = if op == Op::Add { l + r } else { l - r };
                if expected.is_nan() {
                    assert!(
                        actual < (1u64 << 32) && f32::from_bits(actual as u32).is_nan(),
                        "f32 {op:?} expected NaN for ({l_bits:#x}, {r_bits:#x}), got {actual:#x}"
                    );
                } else {
                    assert_eq!(
                        actual,
                        u64::from(expected.to_bits()),
                        "f32 {op:?} mismatch for ({l_bits:#x}, {r_bits:#x})"
                    );
                }
            }
        }

        let mut s64 = selector();
        s64.set_value_types(vec![
            (v(1), f64_closed),
            (v(2), f64_closed),
            (v(3), f64_closed),
        ]);
        s64.nearest_ieee_float_arithmetic(v(3), real(IeeeFloatFormat::Binary64, op), &[v(1), v(2)])
            .unwrap();
        for &l_bits in f64_samples {
            for &r_bits in f64_samples {
                let actual = eval_selected_with_locals(
                    &s64.code,
                    &[(v(1), l_bits), (v(2), r_bits), (v(3), 0)],
                    v(3),
                    1,
                )
                .unwrap();
                let l = f64::from_bits(l_bits);
                let r = f64::from_bits(r_bits);
                let expected = if op == Op::Add { l + r } else { l - r };
                if expected.is_nan() {
                    assert!(
                        f64::from_bits(actual).is_nan(),
                        "f64 {op:?} expected NaN for ({l_bits:#x}, {r_bits:#x}), got {actual:#x}"
                    );
                } else {
                    assert_eq!(
                        actual,
                        expected.to_bits(),
                        "f64 {op:?} mismatch for ({l_bits:#x}, {r_bits:#x})"
                    );
                }
            }
        }
    }

    // Fail-closed arity & type checks for Add/Subtract.
    let mut bad = selector();
    bad.set_value_types(vec![
        (v(1), f32_closed),
        (v(2), f64_closed),
        (v(3), f64_closed),
    ]);
    assert!(
        bad.nearest_ieee_float_arithmetic(v(3), real(IeeeFloatFormat::Binary64, Op::Add), &[v(2)])
            .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(3),
            real(IeeeFloatFormat::Binary64, Op::Subtract),
            &[v(1), v(2)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(1),
            real(IeeeFloatFormat::Binary64, Op::Add),
            &[v(2), v(3)]
        )
        .is_err()
    );
}

#[test]
fn ieee_float_mul_div_sqrt_and_multiply_then_add_execute_on_alpha_vm() {
    use semantic_vocabulary::IeeeFloatFormat;
    use target_vocabulary::{
        IeeeFloatArithmeticOperation as Op, NearestIeeeFloatArithmeticRealization,
    };

    let v = |n| ValueId::new(n).unwrap();
    let f32_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let f64_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let real = |format, operation| NearestIeeeFloatArithmeticRealization {
        operation,
        format,
        x86_scalar_fma: None,
    };

    let f32_samples: &[(u64, u32)] = &[
        (u64::from(0.0f32.to_bits()), 0.0f32.to_bits()),
        (
            (0xDEAD_BEEFu64 << 32) | u64::from((-0.0f32).to_bits()),
            (-0.0f32).to_bits(),
        ),
        (u64::from(1u32), 1u32),                     // min subnormal 2^-149
        (u64::from(0x8000_0001u32), 0x8000_0001u32), // -min subnormal
        (u64::from(0x0040_0000u32), 0x0040_0000u32), // half min normal
        (u64::from(0x007f_ffffu32), 0x007f_ffffu32), // max subnormal
        (
            u64::from(f32::MIN_POSITIVE.to_bits()),
            f32::MIN_POSITIVE.to_bits(),
        ),
        (u64::from(0x1a00_0000u32), 0x1a00_0000u32), // 2^-75 (square = 2^-150 exact tie)
        (u64::from(0x1a00_0001u32), 0x1a00_0001u32), // 2^-75 * (1+2^-23)
        (u64::from(0.5f32.to_bits()), 0.5f32.to_bits()),
        (u64::from(1.0f32.to_bits()), 1.0f32.to_bits()),
        (u64::from((-1.0f32).to_bits()), (-1.0f32).to_bits()),
        (u64::from(0x3f7f_ffffu32), 0x3f7f_ffffu32), // 1.0 - 2^-24
        (u64::from(0x3f80_0001u32), 0x3f80_0001u32), // 1.0 + 2^-23 (odd LSB)
        (u64::from(1.5f32.to_bits()), 1.5f32.to_bits()),
        (u64::from(2.0f32.to_bits()), 2.0f32.to_bits()),
        (u64::from(3.0f32.to_bits()), 3.0f32.to_bits()),
        (u64::from(0x5f80_0000u32), 0x5f80_0000u32), // 2^64 (square overflows)
        (u64::from(f32::MAX.to_bits()), f32::MAX.to_bits()),
        (u64::from((-f32::MAX).to_bits()), (-f32::MAX).to_bits()),
        (u64::from(f32::INFINITY.to_bits()), f32::INFINITY.to_bits()),
        (
            u64::from(f32::NEG_INFINITY.to_bits()),
            f32::NEG_INFINITY.to_bits(),
        ),
        (u64::from(0x7fc0_0001u32), 0x7fc0_0001u32),
        (
            (0xFFFF_FFFFu64 << 32) | u64::from(0xff80_0001u32),
            0xff80_0001u32,
        ),
    ];

    let f64_samples: &[u64] = &[
        0.0f64.to_bits(),
        (-0.0f64).to_bits(),
        1u64,                     // min subnormal 2^-1074
        0x8000_0000_0000_0001u64, // -min subnormal
        0x0008_0000_0000_0000u64, // half min normal
        0x000f_ffff_ffff_ffffu64, // max subnormal
        f64::MIN_POSITIVE.to_bits(),
        0x1e50_0000_0000_0000u64, // 2^-538 (2^-538 * 2^-537 = 2^-1075 tie)
        0x1e60_0000_0000_0000u64, // 2^-537
        0x1e60_0000_0000_0001u64, // 2^-537 * (1+2^-52)
        0.5f64.to_bits(),
        1.0f64.to_bits(),
        (-1.0f64).to_bits(),
        0x3fef_ffff_ffff_ffffu64, // 1.0 - 2^-53
        0x3ff0_0000_0000_0001u64, // 1.0 + 2^-52 (odd LSB)
        0x3ff0_0000_03ff_ffffu64, // 26-bit split boundary all-ones low limb
        1.5f64.to_bits(),
        2.0f64.to_bits(),
        3.0f64.to_bits(),
        0x5ff0_0000_0000_0000u64, // 2^512 (square overflows)
        f64::MAX.to_bits(),
        (-f64::MAX).to_bits(),
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        0x7ff8_0000_0000_0001u64,
        0xfff0_0000_0000_0001u64,
    ];

    // 1. Multiply & Divide matrices for f32 and f64.
    for op in [Op::Multiply, Op::Divide] {
        let mut s32 = selector();
        s32.set_value_types(vec![
            (v(1), f32_closed),
            (v(2), f32_closed),
            (v(3), f32_closed),
        ]);
        s32.nearest_ieee_float_arithmetic(v(3), real(IeeeFloatFormat::Binary32, op), &[v(1), v(2)])
            .unwrap();
        for &(l_raw, l_bits) in f32_samples {
            for &(r_raw, r_bits) in f32_samples {
                let actual = eval_selected_with_locals(
                    &s32.code,
                    &[(v(1), l_raw), (v(2), r_raw), (v(3), 0)],
                    v(3),
                    1,
                )
                .unwrap();
                let l = f32::from_bits(l_bits);
                let r = f32::from_bits(r_bits);
                let expected = if op == Op::Multiply { l * r } else { l / r };
                if expected.is_nan() {
                    assert!(
                        actual < (1u64 << 32) && f32::from_bits(actual as u32).is_nan(),
                        "f32 {op:?} expected NaN for ({l_bits:#x}, {r_bits:#x}), got {actual:#x}"
                    );
                } else {
                    assert_eq!(
                        actual,
                        u64::from(expected.to_bits()),
                        "f32 {op:?} mismatch for ({l_bits:#x}, {r_bits:#x})"
                    );
                }
            }
        }

        let mut s64 = selector();
        s64.set_value_types(vec![
            (v(1), f64_closed),
            (v(2), f64_closed),
            (v(3), f64_closed),
        ]);
        s64.nearest_ieee_float_arithmetic(v(3), real(IeeeFloatFormat::Binary64, op), &[v(1), v(2)])
            .unwrap();
        for &l_bits in f64_samples {
            for &r_bits in f64_samples {
                let actual = eval_selected_with_locals(
                    &s64.code,
                    &[(v(1), l_bits), (v(2), r_bits), (v(3), 0)],
                    v(3),
                    1,
                )
                .unwrap();
                let l = f64::from_bits(l_bits);
                let r = f64::from_bits(r_bits);
                let expected = if op == Op::Multiply { l * r } else { l / r };
                if expected.is_nan() {
                    assert!(
                        f64::from_bits(actual).is_nan(),
                        "f64 {op:?} expected NaN for ({l_bits:#x}, {r_bits:#x}), got {actual:#x}"
                    );
                } else {
                    assert_eq!(
                        actual,
                        expected.to_bits(),
                        "f64 {op:?} mismatch for ({l_bits:#x}, {r_bits:#x})"
                    );
                }
            }
        }
    }

    // 2. SquareRoot across f32 (with dirty upper bits) and f64.
    let sqrt_f32_extra: &[(u64, u32)] = &[
        (u64::from(2u32), 2u32),
        (u64::from(3u32), 3u32),
        (u64::from(0x0080_0001u32), 0x0080_0001u32),
        (u64::from(0.25f32.to_bits()), 0.25f32.to_bits()),
        (u64::from(4.0f32.to_bits()), 4.0f32.to_bits()),
        (u64::from(9.0f32.to_bits()), 9.0f32.to_bits()),
        (u64::from(1e-30f32.to_bits()), 1e-30f32.to_bits()),
        (u64::from(1e30f32.to_bits()), 1e30f32.to_bits()),
    ];
    {
        let mut s32 = selector();
        s32.set_value_types(vec![(v(1), f32_closed), (v(2), f32_closed)]);
        s32.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary32, Op::SquareRoot),
            &[v(1)],
        )
        .unwrap();
        for &(raw, bits) in f32_samples.iter().chain(sqrt_f32_extra.iter()) {
            let actual =
                eval_selected_with_locals(&s32.code, &[(v(1), raw), (v(2), 0)], v(2), 1).unwrap();
            let expected = f32::from_bits(bits).sqrt();
            if expected.is_nan() {
                assert!(
                    actual < (1u64 << 32) && f32::from_bits(actual as u32).is_nan(),
                    "f32 sqrt expected NaN for {bits:#x}, got {actual:#x}"
                );
            } else {
                assert_eq!(
                    actual,
                    u64::from(expected.to_bits()),
                    "f32 sqrt mismatch for {bits:#x}"
                );
            }
        }
    }

    let sqrt_f64_extra: &[u64] = &[
        2u64,
        3u64,
        0x0010_0000_0000_0001u64,
        0.25f64.to_bits(),
        4.0f64.to_bits(),
        9.0f64.to_bits(),
        1e-200f64.to_bits(),
        1e200f64.to_bits(),
    ];
    {
        let mut s64 = selector();
        s64.set_value_types(vec![(v(1), f64_closed), (v(2), f64_closed)]);
        s64.nearest_ieee_float_arithmetic(
            v(2),
            real(IeeeFloatFormat::Binary64, Op::SquareRoot),
            &[v(1)],
        )
        .unwrap();
        for &bits in f64_samples.iter().chain(sqrt_f64_extra.iter()) {
            let actual =
                eval_selected_with_locals(&s64.code, &[(v(1), bits), (v(2), 0)], v(2), 1).unwrap();
            let expected = f64::from_bits(bits).sqrt();
            if expected.is_nan() {
                assert!(
                    f64::from_bits(actual).is_nan(),
                    "f64 sqrt expected NaN for {bits:#x}, got {actual:#x}"
                );
            } else {
                assert_eq!(
                    actual,
                    expected.to_bits(),
                    "f64 sqrt mismatch for {bits:#x}"
                );
            }
        }
    }

    // 3. MultiplyThenAdd (separate product rounding followed by addition rounding).
    {
        let mut s32 = selector();
        s32.set_value_types(vec![
            (v(1), f32_closed),
            (v(2), f32_closed),
            (v(3), f32_closed),
            (v(4), f32_closed),
        ]);
        s32.nearest_ieee_float_arithmetic(
            v(4),
            real(IeeeFloatFormat::Binary32, Op::MultiplyThenAdd),
            &[v(1), v(2), v(3)],
        )
        .unwrap();
        let cases_f32: &[(u32, u32, u32)] = &[
            // Double-rounding check: (1 + 2^-23) * (1 - 2^-23) rounds to 1.0, then + (-1.0) = +0.0
            (0x3f80_0001, 0x3f7f_fffe, (-1.0f32).to_bits()),
            // Overflow in product is not rescued by negative finite addend
            (f32::MAX.to_bits(), 2.0f32.to_bits(), (-f32::MAX).to_bits()),
            // Signed zero rules
            (0.0f32.to_bits(), (-1.0f32).to_bits(), (-0.0f32).to_bits()),
            (0.0f32.to_bits(), 1.0f32.to_bits(), (-0.0f32).to_bits()),
            (1.5f32.to_bits(), 2.5f32.to_bits(), (-3.75f32).to_bits()),
            (f32::INFINITY.to_bits(), 0.0f32.to_bits(), 1.0f32.to_bits()),
        ];
        for &(a, b, c) in cases_f32 {
            let actual = eval_selected_with_locals(
                &s32.code,
                &[
                    (v(1), (0xAAAAu64 << 32) | u64::from(a)),
                    (v(2), (0xBBBBu64 << 32) | u64::from(b)),
                    (v(3), (0xCCCCu64 << 32) | u64::from(c)),
                    (v(4), 0),
                ],
                v(4),
                1,
            )
            .unwrap();
            let expected = (f32::from_bits(a) * f32::from_bits(b)) + f32::from_bits(c);
            if expected.is_nan() {
                assert!(actual < (1u64 << 32) && f32::from_bits(actual as u32).is_nan());
            } else {
                assert_eq!(
                    actual,
                    u64::from(expected.to_bits()),
                    "f32 MultiplyThenAdd mismatch for ({a:#x}, {b:#x}, {c:#x})"
                );
            }
        }
    }
    {
        let mut s64 = selector();
        s64.set_value_types(vec![
            (v(1), f64_closed),
            (v(2), f64_closed),
            (v(3), f64_closed),
            (v(4), f64_closed),
        ]);
        s64.nearest_ieee_float_arithmetic(
            v(4),
            real(IeeeFloatFormat::Binary64, Op::MultiplyThenAdd),
            &[v(1), v(2), v(3)],
        )
        .unwrap();
        let cases_f64: &[(u64, u64, u64)] = &[
            // Double-rounding check: (1 + 2^-52) * (1 - 2^-52) rounds to 1.0, then + (-1.0) = +0.0
            (
                0x3ff0_0000_0000_0001,
                0x3fef_ffff_ffff_fffe,
                (-1.0f64).to_bits(),
            ),
            (f64::MAX.to_bits(), 2.0f64.to_bits(), (-f64::MAX).to_bits()),
            (0.0f64.to_bits(), (-1.0f64).to_bits(), (-0.0f64).to_bits()),
            (0.0f64.to_bits(), 1.0f64.to_bits(), (-0.0f64).to_bits()),
            (1.5f64.to_bits(), 2.5f64.to_bits(), (-3.75f64).to_bits()),
            (f64::INFINITY.to_bits(), 0.0f64.to_bits(), 1.0f64.to_bits()),
        ];
        for &(a, b, c) in cases_f64 {
            let actual = eval_selected_with_locals(
                &s64.code,
                &[(v(1), a), (v(2), b), (v(3), c), (v(4), 0)],
                v(4),
                1,
            )
            .unwrap();
            let expected = (f64::from_bits(a) * f64::from_bits(b)) + f64::from_bits(c);
            if expected.is_nan() {
                assert!(f64::from_bits(actual).is_nan());
            } else {
                assert_eq!(
                    actual,
                    expected.to_bits(),
                    "f64 MultiplyThenAdd mismatch for ({a:#x}, {b:#x}, {c:#x})"
                );
            }
        }
    }

    // 4. Fail-closed arity & type checks.
    let mut bad = selector();
    bad.set_value_types(vec![
        (v(1), f32_closed),
        (v(2), f64_closed),
        (v(3), f64_closed),
        (v(4), f64_closed),
    ]);
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(3),
            real(IeeeFloatFormat::Binary64, Op::Multiply),
            &[v(2)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(3),
            real(IeeeFloatFormat::Binary64, Op::Divide),
            &[v(1), v(2)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(3),
            real(IeeeFloatFormat::Binary64, Op::SquareRoot),
            &[v(2), v(3)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(4),
            real(IeeeFloatFormat::Binary64, Op::MultiplyThenAdd),
            &[v(2), v(3)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(4),
            real(IeeeFloatFormat::Binary64, Op::MultiplyThenAdd),
            &[v(2), v(3), v(1)]
        )
        .is_err()
    );
}

#[test]
fn ieee_float_directed_binary_and_sqrt_execute_on_alpha_vm() {
    use semantic_vocabulary::IeeeFloatFormat;
    use target_vocabulary::{
        IeeeFloatArithmeticOperation as Op, IeeeFloatBinaryOperation as BinOp,
        IeeeFloatRoundingDirection as Dir, NearestIeeeFloatArithmeticRealization,
    };

    let v = |n| ValueId::new(n).unwrap();
    let f32_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let f64_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let real = |format, operation| NearestIeeeFloatArithmeticRealization {
        operation,
        format,
        x86_scalar_fma: None,
    };

    let run_bin = |format, op, dir, a: u64, b: u64| -> u64 {
        let ty = ClosedScalarType::IeeeFloat(format);
        let mut s = selector();
        s.set_value_types(vec![(v(1), ty), (v(2), ty), (v(3), ty)]);
        s.nearest_ieee_float_arithmetic(
            v(3),
            real(
                format,
                Op::DirectedBinary {
                    operation: op,
                    rounding: dir,
                },
            ),
            &[v(1), v(2)],
        )
        .unwrap();
        eval_selected_with_locals(&s.code, &[(v(1), a), (v(2), b), (v(3), 0)], v(3), 1).unwrap()
    };

    let run_sqrt = |format, dir, a: u64| -> u64 {
        let ty = ClosedScalarType::IeeeFloat(format);
        let mut s = selector();
        s.set_value_types(vec![(v(1), ty), (v(2), ty)]);
        s.nearest_ieee_float_arithmetic(
            v(2),
            real(format, Op::DirectedSquareRoot { rounding: dir }),
            &[v(1)],
        )
        .unwrap();
        eval_selected_with_locals(&s.code, &[(v(1), a), (v(2), 0)], v(2), 1).unwrap()
    };

    // --- Binary32 ---
    let f32_p0 = u64::from(0.0f32.to_bits());
    let f32_n0 = u64::from((-0.0f32).to_bits());
    let f32_n0_dirty = (0xDEAD_BEEFu64 << 32) | f32_n0;
    let f32_min_sub = 1u64;
    let f32_neg_min_sub = u64::from(0x8000_0001u32);
    let f32_max_sub = u64::from(0x007f_ffffu32);
    let f32_min_norm = u64::from(f32::MIN_POSITIVE.to_bits());
    let f32_one = u64::from(1.0f32.to_bits());
    let f32_neg_one = u64::from((-1.0f32).to_bits());
    let f32_one_up = u64::from(1.0f32.next_up().to_bits());
    let f32_one_dn = u64::from(1.0f32.next_down().to_bits());
    let f32_neg_one_up = u64::from((-1.0f32).next_up().to_bits());
    let f32_neg_one_dn = u64::from((-1.0f32).next_down().to_bits());
    let f32_tiny = u64::from(1.0e-30f32.to_bits());
    let f32_max = u64::from(f32::MAX.to_bits());
    let f32_neg_max = u64::from((-f32::MAX).to_bits());
    let f32_pinf = u64::from(f32::INFINITY.to_bits());
    let f32_ninf = u64::from(f32::NEG_INFINITY.to_bits());
    let f32_half = u64::from(0.5f32.to_bits());
    let f32_two = u64::from(2.0f32.to_bits());
    let f32_three = u64::from(3.0f32.to_bits());

    // Signed zero & exact cancellation rules across all 3 directed modes.
    for (dir, cancel_zero) in [
        (Dir::TowardZero, f32_p0),
        (Dir::TowardPositive, f32_p0),
        (Dir::TowardNegative, f32_n0),
    ] {
        assert_eq!(
            run_bin(IeeeFloatFormat::Binary32, BinOp::Add, dir, f32_p0, f32_p0),
            f32_p0
        );
        assert_eq!(
            run_bin(
                IeeeFloatFormat::Binary32,
                BinOp::Add,
                dir,
                f32_n0_dirty,
                f32_n0_dirty
            ),
            f32_n0
        );
        assert_eq!(
            run_bin(
                IeeeFloatFormat::Binary32,
                BinOp::Add,
                dir,
                f32_p0,
                f32_n0_dirty
            ),
            cancel_zero
        );
        assert_eq!(
            run_bin(
                IeeeFloatFormat::Binary32,
                BinOp::Subtract,
                dir,
                f32_p0,
                f32_p0
            ),
            cancel_zero
        );
        assert_eq!(
            run_bin(
                IeeeFloatFormat::Binary32,
                BinOp::Add,
                dir,
                f32_one,
                f32_neg_one
            ),
            cancel_zero
        );
        assert_eq!(
            run_bin(
                IeeeFloatFormat::Binary32,
                BinOp::Subtract,
                dir,
                f32_one,
                f32_one
            ),
            cancel_zero
        );
        // True infinity inputs always produce Infinity regardless of rounding mode.
        assert_eq!(
            run_bin(
                IeeeFloatFormat::Binary32,
                BinOp::Add,
                dir,
                f32_pinf,
                f32_one
            ),
            f32_pinf
        );
        assert_eq!(
            run_bin(
                IeeeFloatFormat::Binary32,
                BinOp::Divide,
                dir,
                f32_one,
                f32_p0
            ),
            f32_pinf
        );
        assert_eq!(
            run_bin(
                IeeeFloatFormat::Binary32,
                BinOp::Divide,
                dir,
                f32_neg_one,
                f32_p0
            ),
            f32_ninf
        );
        // sqrt(-0.0) = -0.0 in every rounding mode.
        assert_eq!(
            run_sqrt(IeeeFloatFormat::Binary32, dir, f32_n0_dirty),
            f32_n0
        );
    }

    // Tiny perturbations around +1.0, -1.0, and min_normal.
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardPositive,
            f32_one,
            f32_tiny
        ),
        f32_one_up
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardZero,
            f32_one,
            f32_tiny
        ),
        f32_one
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardNegative,
            f32_one,
            f32_tiny
        ),
        f32_one
    );

    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Subtract,
            Dir::TowardPositive,
            f32_one,
            f32_tiny
        ),
        f32_one
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Subtract,
            Dir::TowardZero,
            f32_one,
            f32_tiny
        ),
        f32_one_dn
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Subtract,
            Dir::TowardNegative,
            f32_one,
            f32_tiny
        ),
        f32_one_dn
    );

    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardPositive,
            f32_neg_one,
            f32_tiny
        ),
        f32_neg_one_up
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardZero,
            f32_neg_one,
            f32_tiny
        ),
        f32_neg_one_up
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardNegative,
            f32_neg_one,
            f32_tiny
        ),
        f32_neg_one
    );

    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Subtract,
            Dir::TowardPositive,
            f32_neg_one,
            f32_tiny
        ),
        f32_neg_one
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Subtract,
            Dir::TowardZero,
            f32_neg_one,
            f32_tiny
        ),
        f32_neg_one
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Subtract,
            Dir::TowardNegative,
            f32_neg_one,
            f32_tiny
        ),
        f32_neg_one_dn
    );

    // Subnormal underflow (`min_sub * 0.5`) across directed rounding modes.
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardPositive,
            f32_min_sub,
            f32_half
        ),
        f32_min_sub
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardZero,
            f32_min_sub,
            f32_half
        ),
        f32_p0
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardNegative,
            f32_min_sub,
            f32_half
        ),
        f32_p0
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardNegative,
            f32_neg_min_sub,
            f32_half
        ),
        f32_neg_min_sub
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardPositive,
            f32_neg_min_sub,
            f32_half
        ),
        f32_n0
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardZero,
            f32_neg_min_sub,
            f32_half
        ),
        f32_n0
    );

    // Finite overflow: `MAX + MAX`, `-MAX + -MAX`, `MAX * 2.0`, `-MAX * 2.0`, `MAX / 0.5`.
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardPositive,
            f32_max,
            f32_max
        ),
        f32_pinf
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardZero,
            f32_max,
            f32_max
        ),
        f32_max
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardNegative,
            f32_max,
            f32_max
        ),
        f32_max
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardNegative,
            f32_neg_max,
            f32_neg_max
        ),
        f32_ninf
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardPositive,
            f32_neg_max,
            f32_neg_max
        ),
        f32_neg_max
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardZero,
            f32_neg_max,
            f32_neg_max
        ),
        f32_neg_max
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Add,
            Dir::TowardPositive,
            f32_max,
            f32_one
        ),
        f32_pinf
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardZero,
            f32_max,
            f32_two
        ),
        f32_max
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardPositive,
            f32_max,
            f32_two
        ),
        f32_pinf
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardPositive,
            f32_neg_max,
            f32_two
        ),
        f32_neg_max
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardNegative,
            f32_neg_max,
            f32_two
        ),
        f32_ninf
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Divide,
            Dir::TowardZero,
            f32_max,
            f32_half
        ),
        f32_max
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Divide,
            Dir::TowardPositive,
            f32_max,
            f32_half
        ),
        f32_pinf
    );

    // Subnormal `max_sub * 1.0000001` carries cleanly into `min_norm` under TowardPositive!
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardPositive,
            f32_max_sub,
            f32_one_up
        ),
        f32_min_norm
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Multiply,
            Dir::TowardZero,
            f32_max_sub,
            f32_one_up
        ),
        f32_max_sub
    );

    // Directed Divide: `1.0 / 3.0` and `-1.0 / 3.0` in f32 (`0x3eaa_aaaa < 1/3 < 0x3eaa_aaab`).
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Divide,
            Dir::TowardZero,
            f32_one,
            f32_three
        ),
        0x3eaa_aaaa
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Divide,
            Dir::TowardNegative,
            f32_one,
            f32_three
        ),
        0x3eaa_aaaa
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Divide,
            Dir::TowardPositive,
            f32_one,
            f32_three
        ),
        0x3eaa_aaab
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Divide,
            Dir::TowardZero,
            f32_neg_one,
            f32_three
        ),
        0xbeaa_aaaa
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Divide,
            Dir::TowardPositive,
            f32_neg_one,
            f32_three
        ),
        0xbeaa_aaaa
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary32,
            BinOp::Divide,
            Dir::TowardNegative,
            f32_neg_one,
            f32_three
        ),
        0xbeaa_aaab
    );

    // Directed SquareRoot: `sqrt(2.0f32)` (`0x3fb5_04f3 < sqrt(2) < 0x3fb5_04f4`) and exact `sqrt(4.0f32) == 2.0f32`.
    assert_eq!(
        run_sqrt(IeeeFloatFormat::Binary32, Dir::TowardZero, f32_two),
        0x3fb5_04f3
    );
    assert_eq!(
        run_sqrt(IeeeFloatFormat::Binary32, Dir::TowardNegative, f32_two),
        0x3fb5_04f3
    );
    assert_eq!(
        run_sqrt(IeeeFloatFormat::Binary32, Dir::TowardPositive, f32_two),
        0x3fb5_04f4
    );
    for dir in Dir::ALL {
        assert_eq!(
            run_sqrt(IeeeFloatFormat::Binary32, dir, u64::from(4.0f32.to_bits())),
            f32_two
        );
    }

    // --- Binary64 ---
    let f64_p0 = 0.0f64.to_bits();
    let f64_n0 = (-0.0f64).to_bits();
    let f64_min_sub = 1u64;
    let f64_neg_min_sub = 0x8000_0000_0000_0001u64;
    let f64_one = 1.0f64.to_bits();
    let f64_neg_one = (-1.0f64).to_bits();
    let f64_one_up = 1.0f64.next_up().to_bits();
    let f64_one_dn = 1.0f64.next_down().to_bits();
    let f64_tiny = 1.0e-100f64.to_bits();
    let f64_max = f64::MAX.to_bits();
    let f64_neg_max = (-f64::MAX).to_bits();
    let f64_pinf = f64::INFINITY.to_bits();
    let f64_ninf = f64::NEG_INFINITY.to_bits();
    let f64_half = 0.5f64.to_bits();
    let f64_two = 2.0f64.to_bits();
    let f64_three = 3.0f64.to_bits();

    // Add/Sub cancellation, tiny perturbation, overflow.
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Add,
            Dir::TowardNegative,
            f64_one,
            f64_neg_one
        ),
        f64_n0
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Add,
            Dir::TowardPositive,
            f64_one,
            f64_neg_one
        ),
        f64_p0
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Add,
            Dir::TowardPositive,
            f64_one,
            f64_tiny
        ),
        f64_one_up
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Subtract,
            Dir::TowardNegative,
            f64_one,
            f64_tiny
        ),
        f64_one_dn
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Add,
            Dir::TowardZero,
            f64_max,
            f64_max
        ),
        f64_max
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Add,
            Dir::TowardPositive,
            f64_max,
            f64_max
        ),
        f64_pinf
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Add,
            Dir::TowardPositive,
            f64_neg_max,
            f64_neg_max
        ),
        f64_neg_max
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Add,
            Dir::TowardNegative,
            f64_neg_max,
            f64_neg_max
        ),
        f64_ninf
    );

    // Multiply & Divide underflow/overflow & `1.0 / 3.0` (`0x3fd5_5555_5555_5555 < 1/3 < 0x3fd5_5555_5555_5556`).
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Multiply,
            Dir::TowardPositive,
            f64_min_sub,
            f64_half
        ),
        f64_min_sub
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Multiply,
            Dir::TowardNegative,
            f64_neg_min_sub,
            f64_half
        ),
        f64_neg_min_sub
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Multiply,
            Dir::TowardZero,
            f64_max,
            f64_two
        ),
        f64_max
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Divide,
            Dir::TowardZero,
            f64_one,
            f64_three
        ),
        0x3fd5_5555_5555_5555
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Divide,
            Dir::TowardPositive,
            f64_one,
            f64_three
        ),
        0x3fd5_5555_5555_5556
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Divide,
            Dir::TowardNegative,
            f64_neg_one,
            f64_three
        ),
        0xbfd5_5555_5555_5556
    );
    assert_eq!(
        run_bin(
            IeeeFloatFormat::Binary64,
            BinOp::Divide,
            Dir::TowardPositive,
            f64_neg_one,
            f64_three
        ),
        0xbfd5_5555_5555_5555
    );

    // Directed SquareRoot in f64: `sqrt(2.0f64)` lies strictly between `0x3ff6_a09e_667f_3bcc` and `0x3ff6_a09e_667f_3bcd`.
    assert_eq!(
        run_sqrt(IeeeFloatFormat::Binary64, Dir::TowardZero, f64_two),
        0x3ff6_a09e_667f_3bcc
    );
    assert_eq!(
        run_sqrt(IeeeFloatFormat::Binary64, Dir::TowardNegative, f64_two),
        0x3ff6_a09e_667f_3bcc
    );
    assert_eq!(
        run_sqrt(IeeeFloatFormat::Binary64, Dir::TowardPositive, f64_two),
        0x3ff6_a09e_667f_3bcd
    );
    assert_eq!(
        run_sqrt(IeeeFloatFormat::Binary64, Dir::TowardNegative, f64_n0),
        f64_n0
    );

    // Fail-closed arity/type checks.
    let mut bad = selector();
    bad.set_value_types(vec![
        (v(1), f32_closed),
        (v(2), f64_closed),
        (v(3), f64_closed),
    ]);
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(3),
            real(
                IeeeFloatFormat::Binary64,
                Op::DirectedBinary {
                    operation: BinOp::Add,
                    rounding: Dir::TowardNegative
                }
            ),
            &[v(1), v(2)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(3),
            real(
                IeeeFloatFormat::Binary64,
                Op::DirectedSquareRoot {
                    rounding: Dir::TowardPositive
                }
            ),
            &[v(2), v(3)]
        )
        .is_err()
    );
}

#[test]
fn ieee_float_fma_and_directed_fma_execute_on_alpha_vm() {
    use semantic_vocabulary::IeeeFloatFormat;
    use target_vocabulary::{
        IeeeFloatArithmeticOperation as Op, IeeeFloatRoundingDirection as Dir,
        NearestIeeeFloatArithmeticRealization,
    };

    let v = |n| ValueId::new(n).unwrap();
    let f32_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let f64_closed = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let real = |format, operation| NearestIeeeFloatArithmeticRealization {
        operation,
        format,
        x86_scalar_fma: None,
    };

    // 1. Dense 12x12x12 = 1,728 triple oracle matrix for f32::mul_add (with dirty upper bits).
    let f32_vals: &[(u64, u32)] = &[
        (u64::from(0.0f32.to_bits()), 0.0f32.to_bits()),
        (
            (0xDEAD_BEEFu64 << 32) | u64::from((-0.0f32).to_bits()),
            (-0.0f32).to_bits(),
        ),
        (u64::from(1u32), 1u32),                     // min subnormal
        (u64::from(0x007f_ffffu32), 0x007f_ffffu32), // max subnormal
        (u64::from(0x3f80_0001u32), 0x3f80_0001u32), // 1 + 2^-23
        (u64::from(0x3f7f_fffeu32), 0x3f7f_fffeu32), // 1 - 2^-23
        (u64::from((-1.0f32).to_bits()), (-1.0f32).to_bits()),
        (u64::from(2.0f32.to_bits()), 2.0f32.to_bits()),
        (u64::from(f32::MAX.to_bits()), f32::MAX.to_bits()),
        (u64::from((-f32::MAX).to_bits()), (-f32::MAX).to_bits()),
        (u64::from(f32::INFINITY.to_bits()), f32::INFINITY.to_bits()),
        (u64::from(0x7fc0_0001u32), 0x7fc0_0001u32),
    ];
    {
        let mut s = selector();
        s.set_value_types(vec![
            (v(1), f32_closed),
            (v(2), f32_closed),
            (v(3), f32_closed),
            (v(4), f32_closed),
        ]);
        s.nearest_ieee_float_arithmetic(
            v(4),
            real(IeeeFloatFormat::Binary32, Op::FusedMultiplyAdd),
            &[v(1), v(2), v(3)],
        )
        .unwrap();
        for &(ar, ab) in f32_vals {
            for &(br, bb) in f32_vals {
                for &(cr, cb) in f32_vals {
                    let actual = eval_selected_with_locals(
                        &s.code,
                        &[(v(1), ar), (v(2), br), (v(3), cr), (v(4), 0)],
                        v(4),
                        1,
                    )
                    .unwrap();
                    let expected =
                        f32::from_bits(ab).mul_add(f32::from_bits(bb), f32::from_bits(cb));
                    if expected.is_nan() {
                        assert!(
                            actual < (1u64 << 32) && f32::from_bits(actual as u32).is_nan(),
                            "f32 FMA expected NaN for ({ab:#x}, {bb:#x}, {cb:#x}), got {actual:#x}"
                        );
                    } else {
                        assert_eq!(
                            actual,
                            u64::from(expected.to_bits()),
                            "f32 FMA mismatch for ({ab:#x}, {bb:#x}, {cb:#x})"
                        );
                    }
                }
            }
        }
    }

    // 2. Dense 12x12x12 = 1,728 triple oracle matrix + deep-cancellation / medium-shift cases for f64::mul_add.
    let f64_vals: &[u64] = &[
        0.0f64.to_bits(),
        (-0.0f64).to_bits(),
        1u64,                     // min subnormal
        0x000f_ffff_ffff_ffffu64, // max subnormal
        0x3ff0_0000_0000_0001u64, // 1 + 2^-52
        0x3fef_ffff_ffff_fffeu64, // 1 - 2^-52
        (-1.0f64).to_bits(),
        2.0f64.to_bits(),
        f64::MAX.to_bits(),
        (-f64::MAX).to_bits(),
        f64::INFINITY.to_bits(),
        0x7ff8_0000_0000_0001u64,
    ];
    let f64_extra: &[(u64, u64, u64)] = &[
        // Full 55+ bit top-word cancellation: (1 + 2^-52)^2 - (1 + 2^-51) = +2^-104!
        (
            0x3ff0_0000_0000_0001,
            0x3ff0_0000_0000_0001,
            0xbff0_0000_0000_0002,
        ),
        // Medium shift (diff = 55, 60, 104, 108) and sticky-only (diff = 120)
        (
            0x3ff0_0000_0000_0001,
            0x3ff0_0000_0000_0001,
            0x3c80_0000_0000_0000,
        ), // +2^-55
        (
            0x3ff0_0000_0000_0001,
            0x3ff0_0000_0000_0001,
            0xbc80_0000_0000_0000,
        ), // -2^-55
        (
            0x3ff0_0000_0000_0001,
            0x3ff0_0000_0000_0001,
            0x3c30_0000_0000_0000,
        ), // +2^-60
        (
            0x3ff0_0000_0000_0001,
            0x3ff0_0000_0000_0001,
            0x3970_0000_0000_0000,
        ), // +2^-104
        (
            0x3ff0_0000_0000_0001,
            0x3ff0_0000_0000_0001,
            0xb970_0000_0000_0000,
        ), // -2^-104
        (
            0x3ff0_0000_0000_0001,
            0x3ff0_0000_0000_0001,
            0x3930_0000_0000_0000,
        ), // +2^-108
        (
            0x3ff0_0000_0000_0001,
            0x3ff0_0000_0000_0001,
            0x3870_0000_0000_0000,
        ), // +2^-120
        // Reverse order: small product added to larger c across small, medium, sticky shifts
        (
            0x3c80_0000_0000_0001,
            0x3ff0_0000_0000_0001,
            1.0f64.to_bits(),
        ),
        (
            0x3970_0000_0000_0001,
            0x3ff0_0000_0000_0001,
            (-1.0f64).to_bits(),
        ),
        // 26-bit split boundary with carry into high limb and subtraction
        (
            0x3ff0_0000_03ff_ffff,
            0x3ff0_0000_03ff_ffff,
            (-1.0f64).to_bits(),
        ),
        // Inf * 0 + Inf = qNaN, Inf * (-1) + Inf = qNaN, (-min_sub) * min_sub + (+0.0) = -0.0
        (
            f64::INFINITY.to_bits(),
            0.0f64.to_bits(),
            f64::INFINITY.to_bits(),
        ),
        (
            f64::INFINITY.to_bits(),
            (-1.0f64).to_bits(),
            f64::INFINITY.to_bits(),
        ),
        (0x8000_0000_0000_0001, 1, 0.0f64.to_bits()),
    ];
    {
        let mut s = selector();
        s.set_value_types(vec![
            (v(1), f64_closed),
            (v(2), f64_closed),
            (v(3), f64_closed),
            (v(4), f64_closed),
        ]);
        s.nearest_ieee_float_arithmetic(
            v(4),
            real(IeeeFloatFormat::Binary64, Op::FusedMultiplyAdd),
            &[v(1), v(2), v(3)],
        )
        .unwrap();
        for &ab in f64_vals {
            for &bb in f64_vals {
                for &cb in f64_vals {
                    let actual = eval_selected_with_locals(
                        &s.code,
                        &[(v(1), ab), (v(2), bb), (v(3), cb), (v(4), 0)],
                        v(4),
                        1,
                    )
                    .unwrap();
                    let expected =
                        f64::from_bits(ab).mul_add(f64::from_bits(bb), f64::from_bits(cb));
                    if expected.is_nan() {
                        assert!(
                            f64::from_bits(actual).is_nan(),
                            "f64 FMA expected NaN for ({ab:#x}, {bb:#x}, {cb:#x}), got {actual:#x}"
                        );
                    } else {
                        assert_eq!(
                            actual,
                            expected.to_bits(),
                            "f64 FMA mismatch for ({ab:#x}, {bb:#x}, {cb:#x})"
                        );
                    }
                }
            }
        }
        for &(ab, bb, cb) in f64_extra {
            let actual = eval_selected_with_locals(
                &s.code,
                &[(v(1), ab), (v(2), bb), (v(3), cb), (v(4), 0)],
                v(4),
                1,
            )
            .unwrap();
            let expected = f64::from_bits(ab).mul_add(f64::from_bits(bb), f64::from_bits(cb));
            if expected.is_nan() {
                assert!(f64::from_bits(actual).is_nan());
            } else {
                assert_eq!(
                    actual,
                    expected.to_bits(),
                    "f64 extra FMA mismatch for ({ab:#x}, {bb:#x}, {cb:#x})"
                );
            }
        }
    }

    // 3. DirectedFusedMultiplyAdd across TowardZero, TowardPositive, TowardNegative (f32 and f64).
    let run_dfma = |format, dir, a: u64, b: u64, c: u64| -> u64 {
        let ty = ClosedScalarType::IeeeFloat(format);
        let mut s = selector();
        s.set_value_types(vec![(v(1), ty), (v(2), ty), (v(3), ty), (v(4), ty)]);
        s.nearest_ieee_float_arithmetic(
            v(4),
            real(format, Op::DirectedFusedMultiplyAdd { rounding: dir }),
            &[v(1), v(2), v(3)],
        )
        .unwrap();
        eval_selected_with_locals(
            &s.code,
            &[(v(1), a), (v(2), b), (v(3), c), (v(4), 0)],
            v(4),
            1,
        )
        .unwrap()
    };

    // f32 directed FMA:
    let f32_p0 = 0u64;
    let f32_n0 = u64::from((-0.0f32).to_bits());
    let f32_one = u64::from(1.0f32.to_bits());
    let f32_neg_one = u64::from((-1.0f32).to_bits());
    let f32_max = u64::from(f32::MAX.to_bits());
    let f32_two = u64::from(2.0f32.to_bits());
    let f32_pinf = u64::from(f32::INFINITY.to_bits());
    // `min_sub * min_sub + min_sub` -> exact = 2^-149 + 2^-298
    assert_eq!(
        run_dfma(IeeeFloatFormat::Binary32, Dir::TowardPositive, 1, 1, 1),
        2
    );
    assert_eq!(
        run_dfma(IeeeFloatFormat::Binary32, Dir::TowardZero, 1, 1, 1),
        1
    );
    assert_eq!(
        run_dfma(IeeeFloatFormat::Binary32, Dir::TowardNegative, 1, 1, 1),
        1
    );
    // `(-min_sub) * min_sub + (+0.0)` -> exact = -2^-298
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary32,
            Dir::TowardNegative,
            0x8000_0001,
            1,
            f32_p0
        ),
        0x8000_0001
    );
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary32,
            Dir::TowardZero,
            0x8000_0001,
            1,
            f32_p0
        ),
        f32_n0
    );
    // Exact cancellation `1.0 * (-1.0) + 1.0` -> -0.0 under TowardNegative, +0.0 otherwise
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary32,
            Dir::TowardNegative,
            f32_one,
            f32_neg_one,
            f32_one
        ),
        f32_n0
    );
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary32,
            Dir::TowardPositive,
            f32_one,
            f32_neg_one,
            f32_one
        ),
        f32_p0
    );
    // `0.0 * 1.0 + (-0.0)` -> -0.0 under TowardNegative, +0.0 otherwise
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary32,
            Dir::TowardNegative,
            f32_p0,
            f32_one,
            f32_n0
        ),
        f32_n0
    );
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary32,
            Dir::TowardPositive,
            f32_p0,
            f32_one,
            f32_n0
        ),
        f32_p0
    );
    // Overflow `f32::MAX * 2.0 + 1.0` -> MAX under TowardZero/Negative, +Inf under TowardPositive
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary32,
            Dir::TowardZero,
            f32_max,
            f32_two,
            f32_one
        ),
        f32_max
    );
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary32,
            Dir::TowardPositive,
            f32_max,
            f32_two,
            f32_one
        ),
        f32_pinf
    );

    // f64 directed FMA:
    let f64_p0 = 0u64;
    let f64_n0 = (-0.0f64).to_bits();
    let f64_one = 1.0f64.to_bits();
    let f64_neg_one = (-1.0f64).to_bits();
    let f64_max = f64::MAX.to_bits();
    let f64_two = 2.0f64.to_bits();
    let f64_pinf = f64::INFINITY.to_bits();
    assert_eq!(
        run_dfma(IeeeFloatFormat::Binary64, Dir::TowardPositive, 1, 1, 1),
        2
    );
    assert_eq!(
        run_dfma(IeeeFloatFormat::Binary64, Dir::TowardZero, 1, 1, 1),
        1
    );
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary64,
            Dir::TowardNegative,
            0x8000_0000_0000_0001,
            1,
            f64_p0
        ),
        0x8000_0000_0000_0001
    );
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary64,
            Dir::TowardNegative,
            f64_one,
            f64_neg_one,
            f64_one
        ),
        f64_n0
    );
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary64,
            Dir::TowardPositive,
            f64_one,
            f64_neg_one,
            f64_one
        ),
        f64_p0
    );
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary64,
            Dir::TowardZero,
            f64_max,
            f64_two,
            f64_one
        ),
        f64_max
    );
    assert_eq!(
        run_dfma(
            IeeeFloatFormat::Binary64,
            Dir::TowardPositive,
            f64_max,
            f64_two,
            f64_one
        ),
        f64_pinf
    );
    // Rescued overflow `f64::MAX * 2.0 + (-f64::MAX)` = f64::MAX in all directed modes!
    for dir in Dir::ALL {
        assert_eq!(
            run_dfma(
                IeeeFloatFormat::Binary64,
                dir,
                f64_max,
                f64_two,
                (-f64::MAX).to_bits()
            ),
            f64_max
        );
    }

    // 4. Fail-closed arity & type checks for FMA / DirectedFusedMultiplyAdd.
    let mut bad = selector();
    bad.set_value_types(vec![
        (v(1), f32_closed),
        (v(2), f64_closed),
        (v(3), f64_closed),
        (v(4), f64_closed),
    ]);
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(4),
            real(IeeeFloatFormat::Binary64, Op::FusedMultiplyAdd),
            &[v(2), v(3)]
        )
        .is_err()
    );
    assert!(
        bad.nearest_ieee_float_arithmetic(
            v(4),
            real(
                IeeeFloatFormat::Binary64,
                Op::DirectedFusedMultiplyAdd {
                    rounding: Dir::TowardNegative
                }
            ),
            &[v(2), v(3), v(1)]
        )
        .is_err()
    );
}

#[test]
fn scalar_representation_view_handles_float_bitcasts() {
    use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType, IeeeFloatFormat};

    let v = |n| ValueId::new(n).unwrap();
    let f32_ty = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let f64_ty = ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let u32_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let i32_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 32).unwrap());
    let u64_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let i64_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap());

    let run = |src_ty, dst_ty, input: u64| -> u64 {
        let mut s = selector();
        s.set_value_types(vec![(v(1), src_ty), (v(2), dst_ty)]);
        s.scalar_representation_view(src_ty, dst_ty, v(2), v(1))
            .unwrap();
        eval_selected(&s.code, &[(v(1), input)], v(2)).unwrap()
    };

    // f32 -> u32 masks away any junk upper bits; f32 -> i32 sign-extends bit 31.
    let neg_one_f32 = u64::from((-1.0f32).to_bits());
    assert_eq!(
        run(f32_ty, u32_ty, 0xdead_beef_0000_0000 | neg_one_f32),
        neg_one_f32
    );
    assert_eq!(
        run(f32_ty, i32_ty, neg_one_f32),
        (-1.0f32).to_bits() as i32 as i64 as u64
    );
    assert_eq!(
        run(f32_ty, i32_ty, u64::from(1.5f32.to_bits())),
        u64::from(1.5f32.to_bits())
    );

    // i32 -> f32 masks sign-extended upper 32 bits to canonical low-32 IEEE bits.
    let neg_one_i32_sext = (-1.0f32).to_bits() as i32 as i64 as u64;
    assert_eq!(run(i32_ty, f32_ty, neg_one_i32_sext), neg_one_f32);
    assert_eq!(run(u32_ty, f32_ty, neg_one_f32), neg_one_f32);

    // f64 <-> u64 / i64 preserves all 64 bits verbatim.
    let neg_pi_f64 = (-std::f64::consts::PI).to_bits();
    assert_eq!(run(f64_ty, u64_ty, neg_pi_f64), neg_pi_f64);
    assert_eq!(run(f64_ty, i64_ty, neg_pi_f64), neg_pi_f64);
    assert_eq!(run(u64_ty, f64_ty, neg_pi_f64), neg_pi_f64);
    assert_eq!(run(i64_ty, f64_ty, neg_pi_f64), neg_pi_f64);
}

#[test]
fn projected_case_membership_and_dispatch_follow_pointer_slots_and_indices() {
    use calling_conventions::{
        ConventionalSumCaseLayout, ConventionalSumLayout, PackedFieldLayout,
        SumDiscriminantEncoding,
    };
    use optimization_core::AcceptedObligationFactIdentity;
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, ObligationId, PlaceId,
    };
    use target_vocabulary::{LegalizedRuntimeIndexOperand, TargetCasePointerSlot};

    let p = |n| PlaceId::new(n).unwrap();
    let v = |n| ValueId::new(n).unwrap();
    let b = |n| BlockId::new(n).unwrap();
    let u64_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    // Sum layout: 16 bytes — 8-byte tag at offset 0, 8-byte u64 payload at offset 8.
    let sum_layout = ConventionalSumLayout {
        shape: calling_conventions::ValueShape::integer(16, 8),
        tag_byte_offset: 0,
        tag_shape: calling_conventions::ValueShape::integer(8, 8),
        case_tag_values: None,
        common_fields: vec![],
        payload_byte_offset: 8,
        cases: vec![
            ConventionalSumCaseLayout { fields: vec![] },
            ConventionalSumCaseLayout {
                fields: vec![PackedFieldLayout {
                    byte_offset: 8,
                    shape: calling_conventions::ValueShape::integer(8, 8),
                }],
            },
        ],
        discriminant: SumDiscriminantEncoding::Tagged,
    };

    // Place 1 holds a local 16-byte slice descriptor [ptr, len] at slot 0;
    // pointer_slots chases offset 0 (no pre-chase indices), then runtime index v(1)
    // with stride 16 selects element i of the backing array of sums!
    let ptr_slots = [TargetCasePointerSlot {
        byte_offset: 0,
        index_start: 0,
        index_end: 0,
        scalar_descriptor: false,
    }];
    let idx_op = LegalizedRuntimeIndexOperand {
        operand: abstract_operations::AbstractResult {
            value: v(1),
            scalar_type: u64_ty.into(),
        },
        stride: 16,
        extent: Some(2),
        obligation: ObligationId::new(1).unwrap(),
        accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
    };

    // Place 2 holds two backing 16-byte sum elements (32 bytes = 4 words):
    //   elem 0: tag=0, payload=0
    //   elem 1: tag=1, payload=777
    let mut s = selector();
    s.set_locals(vec![(p(1), 0), (p(2), 2)]);
    s.set_value_types(vec![
        (v(1), u64_ty),
        (v(2), ClosedScalarType::Boolean),
        (v(3), u64_ty),
    ]);
    // Write backing base address (&place 2) into place 1 word 0, and elem 1 into place 2.
    s.local_address(p(2)).unwrap();
    s.code.push(Instruction::Mov(TEMP1, SCRATCH));
    s.local_address(p(1)).unwrap();
    s.code.push(Instruction::Store(SCRATCH, TEMP1));
    s.local_address(p(2)).unwrap();
    s.code.extend([
        Instruction::Imm(TEMP2, 0),
        Instruction::Store(SCRATCH, TEMP2),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Store(SCRATCH, TEMP2),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Imm(TEMP2, 1),
        Instruction::Store(SCRATCH, TEMP2),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Imm(TEMP2, 777),
        Instruction::Store(SCRATCH, TEMP2),
    ]);
    s.case_membership_projected(
        p(1),
        &ptr_slots,
        &[idx_op],
        1,
        0,
        8,
        SumDiscriminantEncoding::Tagged,
        v(2),
    )
    .unwrap();
    assert_eq!(
        eval_selected_with_locals(&s.code, &[(v(1), 0)], v(2), 6).unwrap(),
        0
    );
    assert_eq!(
        eval_selected_with_locals(&s.code, &[(v(1), 1)], v(2), 6).unwrap(),
        1
    );

    // Projected dispatch: select arm 0 (-> 10) vs arm 1 (-> payload + 100 = 877).
    let mut d = selector();
    d.set_locals(vec![(p(1), 0), (p(2), 2)]);
    d.set_value_types(vec![(v(1), u64_ty), (v(2), u64_ty), (v(3), u64_ty)]);
    d.local_address(p(2)).unwrap();
    d.code.push(Instruction::Mov(TEMP1, SCRATCH));
    d.local_address(p(1)).unwrap();
    d.code.push(Instruction::Store(SCRATCH, TEMP1));
    d.local_address(p(2)).unwrap();
    d.code.extend([
        Instruction::Imm(TEMP2, 0),
        Instruction::Store(SCRATCH, TEMP2),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Store(SCRATCH, TEMP2),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Imm(TEMP2, 1),
        Instruction::Store(SCRATCH, TEMP2),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Imm(TEMP2, 777),
        Instruction::Store(SCRATCH, TEMP2),
    ]);
    let branches = [
        CaseBranch {
            target: b(2),
            case_tag: 0,
            payloads: vec![],
            structural_bindings: &[],
            cleanup_calls: &[],
        },
        CaseBranch {
            target: b(3),
            case_tag: 1,
            payloads: vec![CasePayloadLoad {
                field_byte_offset: 8,
                destination: v(2),
                scalar_type: u64_ty,
            }],
            structural_bindings: &[],
            cleanup_calls: &[],
        },
    ];
    d.emit_case_dispatch_projected(p(1), &ptr_slots, &[idx_op], 0, &sum_layout, &branches)
        .unwrap();
    let done = d.label();
    d.code.extend([
        Instruction::Label(Label::Block(d.machine, b(2))),
        Instruction::Imm(Value(v(3)), 10),
        Instruction::Jump(done),
        Instruction::Label(Label::Block(d.machine, b(3))),
        Instruction::Mov(SCRATCH, Value(v(2))),
        Instruction::Imm(RIGHT_SCRATCH, 100),
        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
        Instruction::Mov(Value(v(3)), SCRATCH),
        Instruction::Label(done),
    ]);
    assert_eq!(
        eval_selected_with_locals(&d.code, &[(v(1), 0), (v(2), 0)], v(3), 6).unwrap(),
        10
    );
    assert_eq!(
        eval_selected_with_locals(&d.code, &[(v(1), 1), (v(2), 0)], v(3), 6).unwrap(),
        877
    );

    // Fail-closed: scalar_descriptor pointer slot and out-of-bounds index range reject.
    let mut bad = selector();
    bad.set_locals(vec![(p(1), 0)]);
    assert!(
        bad.emit_case_base_address(
            p(1),
            &[TargetCasePointerSlot {
                byte_offset: 0,
                index_start: 0,
                index_end: 0,
                scalar_descriptor: true,
            }],
            &[]
        )
        .is_err()
    );
    assert!(
        bad.emit_case_base_address(
            p(1),
            &[TargetCasePointerSlot {
                byte_offset: 0,
                index_start: 0,
                index_end: 2,
                scalar_descriptor: false,
            }],
            &[idx_op]
        )
        .is_err()
    );
}

#[test]
fn accessor_scalar_and_structural_read_write_swap_execute_on_alpha_vm() {
    use semantic_vocabulary::{
        AuthoredFieldStorage, ClosedIntegerType, ClosedScalarType, PlaceId, ScalarType,
        StructuralFieldId, StructuralTypeId,
    };
    use target_vocabulary::storage::AccessorTransfer;
    use terminal_psi::{
        AccessorValue, BindingRelevance, StructuralAccess, StructuralArgument,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralOperationResult, StructuralPathSegment, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalAccessorKind,
        TerminalIdentityIndex,
    };

    let p = |id: u64| PlaceId::new(id).unwrap();
    let v = |id: u64| ValueId::new(id).unwrap();
    let f = |id: u64| StructuralFieldId::new(id).unwrap();
    let t = |id: u64| StructuralTypeId::new(id).unwrap();
    let u64_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let i16_ty =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 16).unwrap());
    let make_ty = |id: StructuralTypeId, shape: StructuralTypeShape| StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex(id.get() as u32),
        quotient_carrier: None,
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: vec![],
    };

    // t(1): Token { a: u64, b: u64 } (16 bytes)
    // t(2): Accessor<Token> (0-byte marker record)
    // t(3): Accessor<i16> (0-byte marker record)
    // t(4): PlacedView { tok @ +0: t(2), delta @ +16: t(3) }
    // t(5): @mutable PlacedView (Reference { MutableBorrow, t(4) })
    let tok_ty = t(1);
    let tok_acc_ty = t(2);
    let i16_acc_ty = t(3);
    let view_ty = t(4);
    let view_ref_ty = t(5);
    let decls = vec![
        make_ty(
            tok_ty,
            StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(10),
                        inline_carrier: None,
                        id: f(1),
                        identity: TerminalIdentityIndex(10),
                        field_type: StructuralFieldType::Scalar(ScalarType::from(u64_ty)),
                        relevance: BindingRelevance::Relevant,
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(11),
                        inline_carrier: None,
                        id: f(2),
                        identity: TerminalIdentityIndex(11),
                        field_type: StructuralFieldType::Scalar(ScalarType::from(u64_ty)),
                        relevance: BindingRelevance::Relevant,
                        storage: None,
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        make_ty(
            tok_acc_ty,
            StructuralTypeShape::Record {
                fields: vec![],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        make_ty(
            i16_acc_ty,
            StructuralTypeShape::Record {
                fields: vec![],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        make_ty(
            view_ty,
            StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(20),
                        inline_carrier: None,
                        id: f(3),
                        identity: TerminalIdentityIndex(20),
                        field_type: StructuralFieldType::Structural(tok_acc_ty),
                        relevance: BindingRelevance::Relevant,
                        storage: Some(AuthoredFieldStorage::Direct { byte_offset: 0 }),
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(21),
                        inline_carrier: None,
                        id: f(4),
                        identity: TerminalIdentityIndex(21),
                        field_type: StructuralFieldType::Structural(i16_acc_ty),
                        relevance: BindingRelevance::Relevant,
                        storage: Some(AuthoredFieldStorage::Direct { byte_offset: 16 }),
                    },
                ],
                storage: StructuralRecordStorage::Authored(
                    semantic_vocabulary::AuthoredRecordStorage {
                        byte_size: 24,
                        byte_alignment: 8,
                    },
                ),
            },
        ),
        make_ty(
            view_ref_ty,
            StructuralTypeShape::Reference {
                access: StructuralAccess::MutableBorrow,
                referent: view_ty,
            },
        ),
    ];

    let native_geometry =
        NativeGeometry::new(&decls, target::NativeTarget::alpha_bootstrap()).unwrap();
    let resolver = StructuralLayoutResolver::new(&decls).unwrap();
    let tok_shape = native_geometry.shape(tok_ty).unwrap();
    assert_eq!(tok_shape.byte_size, 16);

    // Local frame layout (10 words):
    //   p(1) @ word 0: 24-byte backing storage ({ tok: (17, 101) @ +0, delta: -12i16 @ +16 })
    //   p(2) @ word 3: 8-byte @mutable PlacedView pointer -> &p(1)
    //   p(3) @ word 4: 16-byte replacement Token { a: 43, b: 303 }
    //   p(4) @ word 6: 16-byte displaced Token output from Swap
    //   p(5) @ word 8: 16-byte taken Token output from Take
    let mut sel = Selector {
        machine: MachineId::new(1).unwrap(),
        resolver: Some(resolver),
        native_geometry: Some(native_geometry),
        result_passing: AlphaResultPassing::NoneOrZeroSized,
        sret_slot: None,
        call_descriptor_base: 0,
        call_descriptor_count: 0,
        call_copy_base: 0,
        call_copy_words: 0,
        owned_binding_scratch_base: 0,
        owned_binding_scratch_words: 0,
        record_fields: vec![],
        sum_cases: vec![],
        code: vec![],
        next_label: 0,
        descriptors: &[],
        known_constants: &[],
        indirect_targets: vec![],
        uses_indirect_dispatch: false,
        places: vec![],
        values: Vec::new(),
    };
    sel.set_locals(vec![(p(1), 0), (p(2), 3), (p(3), 4), (p(4), 6), (p(5), 8)]);
    sel.set_place_types(vec![
        (p(1), view_ty),
        (p(2), view_ref_ty),
        (p(3), tok_ty),
        (p(4), tok_ty),
        (p(5), tok_ty),
    ]);
    sel.set_value_types(vec![
        (v(1), i16_ty),
        (v(2), i16_ty),
        (v(3), i16_ty),
        (v(4), i16_ty),
        (v(5), u64_ty),
        (v(6), u64_ty),
    ]);

    // Initialize backing p(1): tok = (17, 101), delta = -12i16; p(2) = &p(1); p(3) = (43, 303).
    sel.local_address(p(1)).unwrap();
    sel.code.extend([
        Instruction::Mov(TEMP1, SCRATCH),
        Instruction::Imm(TEMP2, 17),
        Instruction::Store(SCRATCH, TEMP2),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Imm(TEMP2, 101),
        Instruction::Store(SCRATCH, TEMP2),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Imm(TEMP2, (-12i16 as u16) as u64),
        Instruction::Store(SCRATCH, TEMP2),
    ]);
    sel.local_address(p(2)).unwrap();
    sel.code.push(Instruction::Store(SCRATCH, TEMP1));
    sel.local_address(p(3)).unwrap();
    sel.code.extend([
        Instruction::Imm(TEMP2, 43),
        Instruction::Store(SCRATCH, TEMP2),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Imm(TEMP2, 303),
        Instruction::Store(SCRATCH, TEMP2),
    ]);

    let tok_loc = StructuralArgument {
        place: p(2),
        access: StructuralAccess::MutableBorrow,
        path: vec![
            StructuralPathSegment::Referent,
            StructuralPathSegment::Field(TerminalIdentityIndex(20)),
        ],
    };
    let delta_loc = StructuralArgument {
        place: p(2),
        access: StructuralAccess::MutableBorrow,
        path: vec![
            StructuralPathSegment::Referent,
            StructuralPathSegment::Field(TerminalIdentityIndex(21)),
        ],
    };

    // 1. Scalar i16 Read (-12) -> v(2), Swap (-12 -> +25 in v(1)) -> v(3), Read (+25) -> v(4).
    sel.emit_accessor_access(
        &delta_loc,
        &[],
        i16_acc_ty,
        TerminalAccessorKind::Read,
        AccessorValue::Scalar(ScalarType::from(i16_ty)),
        16,
        true,
        &AccessorTransfer::Scalar { replacement: None },
        Some((v(2), i16_ty)),
    )
    .unwrap();
    sel.emit_accessor_access(
        &delta_loc,
        &[],
        i16_acc_ty,
        TerminalAccessorKind::Swap,
        AccessorValue::Scalar(ScalarType::from(i16_ty)),
        16,
        true,
        &AccessorTransfer::Scalar {
            replacement: Some(v(1)),
        },
        Some((v(3), i16_ty)),
    )
    .unwrap();
    sel.emit_accessor_access(
        &delta_loc,
        &[],
        i16_acc_ty,
        TerminalAccessorKind::Read,
        AccessorValue::Scalar(ScalarType::from(i16_ty)),
        16,
        true,
        &AccessorTransfer::Scalar { replacement: None },
        Some((v(4), i16_ty)),
    )
    .unwrap();

    let mk_result = |place: PlaceId, structural_type: StructuralTypeId| StructuralOperationResult {
        place,
        structural_type,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: vec![],
        projected_qualifications: vec![],
        additional_input_qualifications: vec![],
        qualification_establishments: vec![],
        claims: vec![],
    };

    // 2. Structural Token Swap ((17, 101) -> (43, 303) from p(3), displaced -> p(4)),
    //    then Structural Token Take ((43, 303) -> p(5)).
    sel.emit_accessor_access(
        &tok_loc,
        &[],
        tok_acc_ty,
        TerminalAccessorKind::Swap,
        AccessorValue::Structural(tok_ty),
        128,
        true,
        &AccessorTransfer::Structural {
            replacement: Some((
                StructuralArgument {
                    place: p(3),
                    access: StructuralAccess::Owned,
                    path: vec![],
                },
                vec![],
            )),
            displaced: Some(mk_result(p(4), tok_ty)),
            shape: tok_shape,
        },
        None,
    )
    .unwrap();
    sel.emit_accessor_access(
        &tok_loc,
        &[],
        tok_acc_ty,
        TerminalAccessorKind::Take,
        AccessorValue::Structural(tok_ty),
        128,
        true,
        &AccessorTransfer::Structural {
            replacement: None,
            displaced: Some(mk_result(p(5), tok_ty)),
            shape: tok_shape,
        },
        None,
    )
    .unwrap();

    // Load p(4).a + p(4).b into v(5) (expect 17 + 101 = 118) and p(5).a + p(5).b into v(6) (expect 43 + 303 = 346).
    sel.local_address(p(4)).unwrap();
    sel.code.extend([
        Instruction::Load(TEMP1, SCRATCH),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Load(TEMP2, SCRATCH),
        Instruction::Add(TEMP1, TEMP2),
        Instruction::Mov(Value(v(5)), TEMP1),
    ]);
    sel.local_address(p(5)).unwrap();
    sel.code.extend([
        Instruction::Load(TEMP1, SCRATCH),
        Instruction::Add(SCRATCH, STRIDE),
        Instruction::Load(TEMP2, SCRATCH),
        Instruction::Add(TEMP1, TEMP2),
        Instruction::Mov(Value(v(6)), TEMP1),
    ]);

    let inputs = [
        (v(1), 25u64),
        (v(2), 0),
        (v(3), 0),
        (v(4), 0),
        (v(5), 0),
        (v(6), 0),
    ];
    let neg12_sext = (-12i64) as u64;
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(2), 10).unwrap(),
        neg12_sext
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(3), 10).unwrap(),
        neg12_sext
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(4), 10).unwrap(),
        25
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(5), 10).unwrap(),
        118
    );
    assert_eq!(
        eval_selected_with_locals(&sel.code, &inputs, v(6), 10).unwrap(),
        346
    );

    // Fail-closed contract checks: non-stable structural transfer, mismatched accessor type, invalid width.
    assert!(
        sel.emit_accessor_access(
            &tok_loc,
            &[],
            tok_acc_ty,
            TerminalAccessorKind::Take,
            AccessorValue::Structural(tok_ty),
            128,
            false,
            &AccessorTransfer::Structural {
                replacement: None,
                displaced: Some(mk_result(p(5), tok_ty)),
                shape: tok_shape,
            },
            None,
        )
        .is_err()
    );
    assert!(
        sel.emit_accessor_access(
            &delta_loc,
            &[],
            tok_acc_ty,
            TerminalAccessorKind::Read,
            AccessorValue::Scalar(ScalarType::from(i16_ty)),
            16,
            true,
            &AccessorTransfer::Scalar { replacement: None },
            Some((v(2), i16_ty)),
        )
        .is_err()
    );
    assert!(
        sel.emit_accessor_access(
            &delta_loc,
            &[],
            i16_acc_ty,
            TerminalAccessorKind::Read,
            AccessorValue::Scalar(ScalarType::from(i16_ty)),
            24,
            true,
            &AccessorTransfer::Scalar { replacement: None },
            Some((v(2), i16_ty)),
        )
        .is_err()
    );
}

#[test]
fn abort_call_continuation_selects_and_non_alpha_plan_fails_closed() {
    use calling_conventions::{CallSignature, evaluate_call_plan};
    use legalized_operations::LegalizedScalarCall;
    use semantic_vocabulary::CrashCause;
    use target_vocabulary::NativeCallOrigin;
    use terminal_psi::{CrashRouteBucket, CrashRouteGuard};

    let callee = MachineId::new(9).unwrap();
    let empty_sig = CallSignature {
        parameters: vec![],
        result: None,
    };
    let alpha_plan = evaluate_call_plan(CallingPolicy::Alpha, &empty_sig).unwrap();
    let abort_call = LegalizedScalarCall {
        suspension_crossing: None,
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
        source: NativeCallOrigin::Authored,
        target: NativeCallTarget::Machine(callee),
        call_plan: alpha_plan,
        arguments: std::sync::Arc::from([]),
        result_placement: None,
        structural_result: None,
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: std::sync::Arc::from([]),
        crash_continuations: vec![CrashRouteBucket {
            cause: CrashCause::Abort,
            alternatives: vec![CrashRouteGuard::Truth],
        }]
        .into(),
    };

    // Calls carrying `crashes? Abort` continuations lower cleanly on Alpha.
    let mut sel_call = selector();
    sel_call.call(&abort_call, None, None).unwrap();
    assert_eq!(sel_call.code, [Instruction::Call(Label::Function(callee))]);

    // Negative twin: non-Alpha calling convention still fails closed with diagnostic context.
    let mut bad_call = abort_call;
    bad_call.call_plan = evaluate_call_plan(CallingPolicy::SystemVAMD64, &empty_sig).unwrap();
    let mut sel_bad = selector();
    let err = sel_bad
        .call(&bad_call, None, None)
        .expect_err("non-Alpha call plan must fail closed");
    assert!(
        err.contains("unsupported Alpha call contract") && err.contains("has_alpha_plan=false"),
        "unexpected error: {err}"
    );
}

#[test]
fn wide_128_bit_arithmetic_bitwise_shifts_compare_and_casts_execute_on_alpha_vm() {
    use legalized_operations::{
        LegalizedExactIntegerOperator as Op, LegalizedSaturatingOperator as SatOp,
        LegalizedScalarComparison as Cmp,
    };
    use semantic_vocabulary::{ClosedScalarType, IntegerSign, IntegerType, IntegerValue};

    let i128_ty = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    let u128_ty = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    let i64_ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let i128_closed =
        ClosedScalarType::try_from(semantic_vocabulary::ScalarType::Integer(i128_ty)).unwrap();
    let u128_closed =
        ClosedScalarType::try_from(semantic_vocabulary::ScalarType::Integer(u128_ty)).unwrap();
    let i64_closed =
        ClosedScalarType::try_from(semantic_vocabulary::ScalarType::Integer(i64_ty)).unwrap();
    let u64_closed =
        ClosedScalarType::try_from(semantic_vocabulary::ScalarType::Integer(u64_ty)).unwrap();

    let v = |n: u64| ValueId::new(n).unwrap();
    let run_wide_with_inputs = |build: &dyn Fn(&mut Selector<'_>) -> Result<(), String>,
                                wide_vals: &[(ValueId, usize)],
                                types: &[(ValueId, ClosedScalarType)],
                                narrow_inputs: &[(ValueId, u64)],
                                out_wide: ValueId|
     -> u128 {
        let mut sel = selector();
        sel.set_wide_values(wide_vals.iter().copied());
        sel.set_value_types(types.iter().copied());
        build(&mut sel).unwrap();
        // Extract lo and hi into narrow outputs via two separate runs? No:
        // pack lo and hi? Better: read lo in run 1 and hi in run 2, or emit lo/hi to two u64s!
        let out_lo = v(900);
        let out_hi = v(901);
        let slot = sel.wide_value_slot(out_wide).unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(slot),
            Instruction::Load(Value(out_lo), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(slot),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(out_hi), SCRATCH),
        ]);
        let local_words = wide_vals.iter().map(|&(_, s)| s + 2).max().unwrap_or(0);
        let lo = eval_selected_with_locals(&lo_code, narrow_inputs, out_lo, local_words).unwrap();
        let hi = eval_selected_with_locals(&hi_code, narrow_inputs, out_hi, local_words).unwrap();
        u128::from(lo) | (u128::from(hi) << 64)
    };
    let run_wide = |build: &dyn Fn(&mut Selector<'_>) -> Result<(), String>,
                    wide_vals: &[(ValueId, usize)],
                    types: &[(ValueId, ClosedScalarType)],
                    out_wide: ValueId|
     -> u128 { run_wide_with_inputs(build, wide_vals, types, &[], out_wide) };

    // 1. Add, Sub, Mul, Div, Rem (u128) including carry/borrow across bit 64 and d >= 2^127.
    let u128_cases: &[(u128, u128)] = &[
        (0, 1),
        (u128::from(u64::MAX), 1),
        (u128::from(u64::MAX), u128::from(u64::MAX)),
        (u128::MAX, 1),
        (u128::MAX, 1u128 << 127),
        (u128::MAX, (1u128 << 127) + 7),
        (
            0x1234_5678_9abc_def0_fedc_ba98_7654_3210,
            0x0000_0001_0000_0003,
        ),
    ];
    let wv = [(v(1), 0), (v(2), 2), (v(3), 4)];
    let utypes = [
        (v(1), u128_closed),
        (v(2), u128_closed),
        (v(3), u128_closed),
    ];
    for &(a, b) in u128_cases {
        for (op, expected) in [
            (Op::Add, a.wrapping_add(b)),
            (Op::Subtract, a.wrapping_sub(b)),
            (Op::Multiply, a.wrapping_mul(b)),
            (Op::Divide, a.wrapping_div(b)),
            (Op::Remainder, a.wrapping_rem(b)),
        ] {
            let got = run_wide(
                &|sel| {
                    sel.wide_constant(v(1), IntegerValue::Unsigned(a))?;
                    sel.wide_constant(v(2), IntegerValue::Unsigned(b))?;
                    sel.arithmetic(op, true, u128_ty, v(3), v(1), v(2))
                },
                &wv,
                &utypes,
                v(3),
            );
            assert_eq!(got, expected, "u128 {op:?}({a:#x}, {b:#x})");
        }
    }

    // 2. Signed i128 Add, Sub, Mul, Div, Rem including i128::MIN and negative combinations.
    let i128_cases: &[(i128, i128)] = &[
        (i128::MIN, -1),
        (i128::MIN, 2),
        (i128::MAX, -3),
        (
            -1_000_000_000_000_000_000_000_000_000i128,
            123_456_789_012_345i128,
        ),
        (
            -1_000_000_000_000_000_000_000_000_000i128,
            -123_456_789_012_345i128,
        ),
    ];
    let itypes = [
        (v(1), i128_closed),
        (v(2), i128_closed),
        (v(3), i128_closed),
    ];
    for &(a, b) in i128_cases {
        for (op, expected) in [
            (Op::Add, a.wrapping_add(b) as u128),
            (Op::Subtract, a.wrapping_sub(b) as u128),
            (Op::Multiply, a.wrapping_mul(b) as u128),
            (Op::Divide, a.wrapping_div(b) as u128),
            (Op::Remainder, a.wrapping_rem(b) as u128),
        ] {
            let got = run_wide(
                &|sel| {
                    sel.wide_constant(v(1), IntegerValue::Signed(a))?;
                    sel.wide_constant(v(2), IntegerValue::Signed(b))?;
                    sel.arithmetic(op, true, i128_ty, v(3), v(1), v(2))
                },
                &wv,
                &itypes,
                v(3),
            );
            assert_eq!(got, expected, "i128 {op:?}({a}, {b})");
        }
    }

    // 3. Bitwise NOT / AND / OR / XOR on 128-bit.
    let a = 0xf0e1_d2c3_b4a5_9687_7869_5a4b_3c2d_1e0fu128;
    let b = 0x0f1e_2d3c_4b5a_6978_8796_a5b4_c3d2_e1f0u128;
    assert_eq!(
        run_wide(
            &|sel| {
                sel.wide_constant(v(1), IntegerValue::Unsigned(a))?;
                sel.bitwise_not(u128_ty, v(3), v(1))
            },
            &wv,
            &utypes,
            v(3),
        ),
        !a
    );
    for (op, expected) in [
        (integer::BitwiseOp::And, a & b),
        (integer::BitwiseOp::Or, a | b),
        (integer::BitwiseOp::Xor, a ^ b),
    ] {
        let got = run_wide(
            &|sel| {
                sel.wide_constant(v(1), IntegerValue::Unsigned(a))?;
                sel.wide_constant(v(2), IntegerValue::Unsigned(b))?;
                sel.bitwise(op, u128_ty, v(3), v(1), v(2))
            },
            &wv,
            &utypes,
            v(3),
        );
        assert_eq!(got, expected, "u128 bitwise {op:?}");
    }

    // 4. Shifts (left, logical right, arithmetic right) across bit-64 boundary.
    let shift_val_u = 0x8000_0000_0000_0001_0000_0000_0000_0005u128;
    let shift_val_i = shift_val_u as i128;
    for &cnt in &[0u32, 1, 63, 64, 65, 127, 130] {
        let got_shl = run_wide_with_inputs(
            &|sel| {
                sel.wide_constant(v(1), IntegerValue::Unsigned(shift_val_u))?;
                sel.shift(false, true, u128_ty, false, v(3), v(1), v(4))
            },
            &[(v(1), 0), (v(3), 2)],
            &[(v(1), u128_closed), (v(3), u128_closed), (v(4), u64_closed)],
            &[(v(4), u64::from(cnt))],
            v(3),
        );
        assert_eq!(got_shl, shift_val_u.wrapping_shl(cnt), "u128 shl {cnt}");

        let got_lshr = run_wide_with_inputs(
            &|sel| {
                sel.wide_constant(v(1), IntegerValue::Unsigned(shift_val_u))?;
                sel.shift(true, true, u128_ty, false, v(3), v(1), v(4))
            },
            &[(v(1), 0), (v(3), 2)],
            &[(v(1), u128_closed), (v(3), u128_closed), (v(4), u64_closed)],
            &[(v(4), u64::from(cnt))],
            v(3),
        );
        assert_eq!(got_lshr, shift_val_u.wrapping_shr(cnt), "u128 lshr {cnt}");

        let got_ashr = run_wide_with_inputs(
            &|sel| {
                sel.wide_constant(v(1), IntegerValue::Signed(shift_val_i))?;
                sel.shift(true, true, i128_ty, false, v(3), v(1), v(4))
            },
            &[(v(1), 0), (v(3), 2)],
            &[(v(1), i128_closed), (v(3), i128_closed), (v(4), u64_closed)],
            &[(v(4), u64::from(cnt))],
            v(3),
        );
        assert_eq!(
            got_ashr,
            shift_val_i.wrapping_shr(cnt) as u128,
            "i128 ashr {cnt}"
        );
    }

    // 5. Comparisons (Equal, Less, LessOrEqual) on signed, unsigned, and mixed signed/unsigned.
    for &(la, rb) in &[(-1i128, 0u128), (0i128, 0u128), (5i128, 1u128 << 100)] {
        for (pred, expected) in [
            (Cmp::Equal, la >= 0 && (la as u128) == rb),
            (Cmp::LessThan, la < 0 || (la as u128) < rb),
            (Cmp::LessOrEqual, la < 0 || (la as u128) <= rb),
        ] {
            let mut sel = selector();
            sel.set_wide_values(vec![(v(1), 0), (v(2), 2)]);
            sel.set_value_types(vec![(v(1), i128_closed), (v(2), u128_closed)]);
            sel.wide_constant(v(1), IntegerValue::Signed(la)).unwrap();
            sel.wide_constant(v(2), IntegerValue::Unsigned(rb)).unwrap();
            sel.compare(pred, [i128_closed, u128_closed], v(3), v(1), v(2))
                .unwrap();
            let got = eval_selected_with_locals(&sel.code, &[], v(3), 4).unwrap();
            assert_eq!(got, u64::from(expected), "mixed cmp {pred:?}({la}, {rb})");
        }
    }

    // 6. Widen narrow -> wide and exact cast wide -> narrow.
    let widened_neg = run_wide_with_inputs(
        &|sel| sel.wide_cast_or_widen(v(3), v(4)),
        &[(v(3), 0)],
        &[(v(3), i128_closed), (v(4), i64_closed)],
        &[(v(4), (-42i64) as u64)],
        v(3),
    );
    assert_eq!(widened_neg, (-42i128) as u128);

    let widened_u64 = run_wide_with_inputs(
        &|sel| sel.wide_cast_or_widen(v(3), v(4)),
        &[(v(3), 0)],
        &[(v(3), u128_closed), (v(4), u64_closed)],
        &[(v(4), u64::MAX)],
        v(3),
    );
    assert_eq!(widened_u64, u128::from(u64::MAX));

    // 7. Saturating u128 add/sub.
    assert_eq!(
        run_wide(
            &|sel| {
                sel.wide_constant(v(1), IntegerValue::Unsigned(u128::MAX - 5))?;
                sel.wide_constant(v(2), IntegerValue::Unsigned(10))?;
                sel.saturating_binary(SatOp::Add, u128_ty, v(3), v(1), v(2))
            },
            &wv,
            &utypes,
            v(3),
        ),
        u128::MAX
    );
    assert_eq!(
        run_wide(
            &|sel| {
                sel.wide_constant(v(1), IntegerValue::Unsigned(5))?;
                sel.wide_constant(v(2), IntegerValue::Unsigned(10))?;
                sel.saturating_binary(SatOp::Subtract, u128_ty, v(3), v(1), v(2))
            },
            &wv,
            &utypes,
            v(3),
        ),
        0
    );
}

#[test]
fn packed_integer_14_ops_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as BinOp, PackedIntegerUnaryOperation as UnOp,
    };
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };

    let emit_write_16 = |sel: &mut Selector<'_>, place: PlaceId, bytes: [u8; 16]| {
        let lo = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
        let hi = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
        sel.local_address(place).unwrap();
        sel.code.extend([
            Instruction::Imm(TEMP1, lo),
            Instruction::Imm(TEMP2, hi),
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
    };

    let eval_16 = |build: &dyn Fn(&mut Selector<'_>) -> Result<(), String>| -> [u8; 16] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4)]);
        build(&mut sel).unwrap();
        let out_lo = v(50);
        let out_hi = v(51);
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Load(Value(out_lo), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(out_hi), SCRATCH),
        ]);
        let lo = eval_selected_with_locals(&lo_code, &[], out_lo, 6).unwrap();
        let hi = eval_selected_with_locals(&hi_code, &[], out_hi, 6).unwrap();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&lo.to_le_bytes());
        out[8..16].copy_from_slice(&hi.to_le_bytes());
        out
    };

    let left: [u8; 16] = [
        0x00, 0x11, 0x22, 0x33, 0x80, 0x99, 0xaa, 0xff, 0x01, 0x02, 0x7f, 0x80, 0xc0, 0xd0, 0xe0,
        0xf0,
    ];
    let right: [u8; 16] = [
        0x0f, 0x11, 0x00, 0xcc, 0x05, 0x10, 0x80, 0x01, 0x01, 0x0f, 0x0a, 0x0b, 0xff, 0x02, 0x00,
        0x07,
    ];

    // Binary ops (8)
    let expected_or: [u8; 16] = std::array::from_fn(|i| left[i] | right[i]);
    let expected_and: [u8; 16] = std::array::from_fn(|i| left[i] & right[i]);
    let expected_andnot: [u8; 16] = std::array::from_fn(|i| (!left[i]) & right[i]);
    let expected_add: [u8; 16] = std::array::from_fn(|i| left[i].wrapping_add(right[i]));
    let expected_eq: [u8; 16] = std::array::from_fn(|i| if left[i] == right[i] { 0xff } else { 0 });
    let expected_shuf: [u8; 16] = std::array::from_fn(|i| {
        if (right[i] as usize) < 16 {
            left[right[i] as usize]
        } else {
            0
        }
    });
    let mut expected_unpack_lo = [0u8; 16];
    expected_unpack_lo[0..8].copy_from_slice(&left[0..8]);
    expected_unpack_lo[8..16].copy_from_slice(&right[0..8]);
    let mut expected_unpack_hi = [0u8; 16];
    expected_unpack_hi[0..8].copy_from_slice(&left[8..16]);
    expected_unpack_hi[8..16].copy_from_slice(&right[8..16]);

    for (op, expected) in [
        (BinOp::BitOrU8x16, expected_or),
        (BinOp::BitAndU8x16, expected_and),
        (BinOp::BitAndNotU8x16, expected_andnot),
        (BinOp::WrappingAddU8x16, expected_add),
        (BinOp::CmpEqU8x16, expected_eq),
        (BinOp::ShuffleBytesU8x16, expected_shuf),
        (BinOp::UnpackLowQuadwordsU8x16, expected_unpack_lo),
        (BinOp::UnpackHighQuadwordsU8x16, expected_unpack_hi),
    ] {
        let got = eval_16(&|sel| {
            emit_write_16(sel, p(1), left);
            emit_write_16(sel, p(2), right);
            sel.packed_integer_binary(p(3), op, &arg(p(1)), &arg(p(2)))
        });
        assert_eq!(got, expected, "PackedIntegerBinary {op:?}");
    }

    // Unary copy/cast ops (4)
    for op in [
        UnOp::CastU16x8ToI16x8,
        UnOp::CastI16x8ToU16x8,
        UnOp::LoadLeU16x8,
        UnOp::StoreLeU16x8,
    ] {
        let got = eval_16(&|sel| {
            emit_write_16(sel, p(1), left);
            sel.packed_integer_unary(p(3), op, &arg(p(1)))
        });
        assert_eq!(got, left, "PackedIntegerUnary {op:?}");
    }

    // ShiftRightLogicalI16x8 { count } (counts 0, 4, 15)
    for &count in &[0u8, 4, 15] {
        let mut expected = [0u8; 16];
        for lane in 0..8 {
            let val = u16::from_le_bytes([left[2 * lane], left[2 * lane + 1]]);
            let shifted = val >> count;
            expected[2 * lane..2 * lane + 2].copy_from_slice(&shifted.to_le_bytes());
        }
        let got = eval_16(&|sel| {
            emit_write_16(sel, p(1), left);
            sel.packed_integer_unary(p(3), UnOp::ShiftRightLogicalI16x8 { count }, &arg(p(1)))
        });
        assert_eq!(got, expected, "ShiftRightLogicalI16x8 {{ count: {count} }}");
    }

    // MovemaskU8x16 -> 4-byte LE u32 in result slot
    let mut expected_mask = 0u32;
    for (i, &byte) in left.iter().enumerate() {
        if (byte & 0x80) != 0 {
            expected_mask |= 1u32 << i;
        }
    }
    let got_mask_bytes = eval_16(&|sel| {
        emit_write_16(sel, p(1), left);
        sel.packed_integer_unary(p(3), UnOp::MovemaskU8x16, &arg(p(1)))
    });
    assert_eq!(
        u32::from_le_bytes(got_mask_bytes[0..4].try_into().unwrap()),
        expected_mask,
        "MovemaskU8x16"
    );

    // Negative twin: ShiftRightLogicalI16x8 with out-of-range count >= 16 fails closed.
    let mut sel_bad = selector();
    sel_bad.set_locals(vec![(p(1), 0), (p(3), 2)]);
    assert!(
        sel_bad
            .packed_integer_unary(p(3), UnOp::ShiftRightLogicalI16x8 { count: 16 }, &arg(p(1)))
            .is_err()
    );
}

#[test]
fn runtime_helpers_deduplicate_and_preserve_allocatable_registers() {
    use super::super::{AlphaRuntimeHelper, collect_used_helpers, runtime_helpers_code};
    use super::integer::BitwiseOp;
    use legalized_operations::LegalizedExactIntegerOperator as Operator;
    use semantic_vocabulary::{BlockId, IntegerType};

    let v = |raw: u64| ValueId::new(raw).unwrap();
    let mut sel = selector();
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    // Emit ten repeated bitwise XORs and unsigned 64-bit divisions; each helper
    // should be called inline and emitted only once in the shared runtime tail.
    sel.bitwise(BitwiseOp::Xor, u64_ty, v(3), v(1), v(2))
        .unwrap();
    for _ in 0..9 {
        sel.bitwise(BitwiseOp::Xor, u64_ty, v(3), v(3), v(2))
            .unwrap();
    }
    sel.arithmetic(Operator::Divide, false, u64_ty, v(4), v(3), v(2))
        .unwrap();
    sel.arithmetic(Operator::Divide, false, u64_ty, v(4), v(4), v(2))
        .unwrap();

    let used = collect_used_helpers(&sel.code);
    assert_eq!(
        used,
        AlphaRuntimeHelper::BitwiseXor.bit() | AlphaRuntimeHelper::DivU64.bit()
    );
    let helpers = runtime_helpers_code(used);
    assert_eq!(
        helpers
            .iter()
            .filter(|inst| matches!(inst, Instruction::Label(Label::RuntimeHelper(_))))
            .count(),
        2
    );
    // Register allocation must not mark RuntimeHelper calls as clobbering R16..R31.
    let call_sites: Vec<_> = sel
        .code
        .iter()
        .filter(|inst| matches!(inst, Instruction::Call(Label::RuntimeHelper(_))))
        .collect();
    assert_eq!(call_sites.len(), 12);
    let block_id = BlockId::new(1).unwrap();
    for inst in &sel.code {
        if matches!(inst, Instruction::Call(Label::RuntimeHelper(_))) {
            let block = super::operands::block(block_id, Vec::new(), std::slice::from_ref(inst));
            assert!(
                block.instructions.is_empty(),
                "RuntimeHelper call must not clobber R16..R31"
            );
        }
    }
    let fn_call = [Instruction::Call(Label::Function(
        MachineId::new(1).unwrap(),
    ))];
    let fn_block = super::operands::block(block_id, Vec::new(), &fn_call);
    assert_eq!(fn_block.instructions.len(), 1);
    assert!(fn_block.instructions[0].call);

    // 10 XORs with `b` cancel back to `a`, then divide twice by `b`.
    let a = 0xfeed_face_cafe_babe_u64;
    let b = 0x1000_u64;
    let got = eval_selected(&sel.code, &[(v(1), a), (v(2), b), (v(3), 0)], v(4)).unwrap();
    assert_eq!(got, (a / b) / b);
}

#[test]
fn alpha_o1_constant_shifts_and_bitwise_imm_fast_paths() {
    use super::integer::BitwiseOp;
    use semantic_vocabulary::{ClosedIntegerType, IntegerSign, IntegerType};

    let v = |id: u64| ValueId::new(id).unwrap();
    let u64_int = IntegerType::from(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let i64_int = IntegerType::from(ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap());
    let u8_int = IntegerType::from(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap());

    // 1. Constant shifts (SHL, SHR_U, SHR_S across 0, 1, 7, 62, 63) emit zero shift helpers.
    for &(shift_amount, right, signed, input, expected) in &[
        (0u64, false, false, 0x1234_5678u64, 0x1234_5678u64),
        (
            7u64,
            false,
            false,
            0x0123_4567_89ab_cdefu64,
            0x0123_4567_89ab_cdefu64 << 7,
        ),
        (63u64, false, false, 1u64, 1u64 << 63),
        (1u64, true, false, u64::MAX, u64::MAX >> 1),
        (
            7u64,
            true,
            false,
            0x8000_0000_0000_0080u64,
            0x8000_0000_0000_0080u64 >> 7,
        ),
        (62u64, true, false, 0xc000_0000_0000_0000u64, 3u64),
        (63u64, true, false, 0x8000_0000_0000_0000u64, 1u64),
        (63u64, true, false, 0x7fff_ffff_ffff_ffffu64, 0u64),
        (1u64, true, true, i64::MIN as u64, (i64::MIN >> 1) as u64),
        (1u64, true, true, (-3i64) as u64, (-2i64) as u64),
        (7u64, true, true, (-1i64) as u64, (-1i64) as u64),
        (62u64, true, true, i64::MIN as u64, (-2i64) as u64),
        (63u64, true, true, i64::MIN as u64, (-1i64) as u64),
        (63u64, true, true, i64::MAX as u64, 0u64),
    ] {
        let constants = [(v(2), shift_amount)];
        let mut sel = selector();
        sel.known_constants = &constants;
        let ty = if signed { i64_int } else { u64_int };
        sel.shift(right, true, ty, false, v(3), v(1), v(2)).unwrap();
        assert!(
            !sel.code.iter().any(|inst| matches!(
                inst,
                Instruction::Call(Label::RuntimeHelper(
                    AlphaRuntimeHelper::ShiftLeft64
                        | AlphaRuntimeHelper::ShiftRightU64
                        | AlphaRuntimeHelper::ShiftRightI64
                ))
            )),
            "constant shift ({shift_amount}, right={right}, signed={signed}) must not call shift helper"
        );
        let got = eval_selected(&sel.code, &[(v(1), input), (v(2), shift_amount)], v(3)).unwrap();
        assert_eq!(got, expected);
    }

    // 2. Constant-mask bitwise ops (AND 0 / !0 / 2^k-1, OR 0 / !0, XOR 0 / !0) emit zero bitwise helpers.
    let sample = 0xfedc_ba98_7654_3210u64;
    for &(op, mask, expected) in &[
        (BitwiseOp::And, 0u64, 0u64),
        (BitwiseOp::And, u64::MAX, sample),
        (BitwiseOp::And, 0xffu64, sample & 0xff),
        (BitwiseOp::And, 0xffff_ffffu64, sample & 0xffff_ffff),
        (
            BitwiseOp::And,
            (1u64 << 63) - 1,
            sample & ((1u64 << 63) - 1),
        ),
        (BitwiseOp::Or, 0u64, sample),
        (BitwiseOp::Or, u64::MAX, u64::MAX),
        (BitwiseOp::Xor, 0u64, sample),
        (BitwiseOp::Xor, u64::MAX, !sample),
    ] {
        let constants = [(v(2), mask)];
        let mut sel = selector();
        sel.known_constants = &constants;
        sel.bitwise(op, u64_int, v(3), v(1), v(2)).unwrap();
        assert!(
            !sel.code.iter().any(|inst| matches!(
                inst,
                Instruction::Call(Label::RuntimeHelper(
                    AlphaRuntimeHelper::BitwiseAnd
                        | AlphaRuntimeHelper::BitwiseOr
                        | AlphaRuntimeHelper::BitwiseXor
                ))
            )),
            "constant bitwise ({op:?}, mask={mask:#x}) must not call bitwise helper"
        );
        let got = eval_selected(&sel.code, &[(v(1), sample), (v(2), mask)], v(3)).unwrap();
        assert_eq!(got, expected);
    }

    // 3. Narrow LeadingZeros (u8) uses O(1) constant left shift instead of ShiftLeft64 helper.
    let mut sel = selector();
    sel.bit_op(
        semantic_vocabulary::ScalarBitOperation::LeadingZeros,
        u8_int,
        v(2),
        v(1),
    )
    .unwrap();
    assert!(!sel.code.iter().any(|inst| matches!(
        inst,
        Instruction::Call(Label::RuntimeHelper(AlphaRuntimeHelper::ShiftLeft64))
    )));
    assert_eq!(
        eval_selected(&sel.code, &[(v(1), 0x08u64)], v(2)).unwrap(),
        4
    );
    assert_eq!(
        eval_selected(&sel.code, &[(v(1), 0x00u64)], v(2)).unwrap(),
        8
    );

    // 4. CountOnes (Popcnt64) emits and links the Popcnt64 runtime helper and executes bit-exact.
    let mut popcnt_sel = selector();
    popcnt_sel
        .bit_op(
            semantic_vocabulary::ScalarBitOperation::CountOnes,
            u64_int,
            v(2),
            v(1),
        )
        .unwrap();
    for &(input, expected) in &[
        (0u64, 0u64),
        (1u64, 1u64),
        (1u64 << 63, 1u64),
        (0x5555_5555_5555_5555u64, 32u64),
        (
            0xf00d_cafe_babe_1234u64,
            u64::from(0xf00d_cafe_babe_1234u64.count_ones()),
        ),
        (u64::MAX, 64u64),
    ] {
        assert_eq!(
            eval_selected(&popcnt_sel.code, &[(v(1), input)], v(2)).unwrap(),
            expected
        );
    }

    // 5. Algebraic identities and u64 power-of-two div/rem bypass DivU64/RemU64 helpers.
    for &(divisor, input) in &[
        (1u64, u64::MAX),
        (2u64, u64::MAX),
        (8u64, 0x8000_0000_0000_0017u64),
        (256u64, 0xfedc_ba98_7654_3210u64),
        (1u64 << 63, u64::MAX),
        (1u64 << 63, 1u64 << 63),
        (1u64 << 63, (1u64 << 63) - 1),
    ] {
        let constants = [(v(2), divisor)];
        for op in [Operator::Divide, Operator::Remainder] {
            let mut sel = selector();
            sel.known_constants = &constants;
            sel.arithmetic(op, true, u64_int, v(3), v(1), v(2)).unwrap();
            assert!(!sel.code.iter().any(|inst| matches!(
                inst,
                Instruction::Call(Label::RuntimeHelper(
                    AlphaRuntimeHelper::DivU64 | AlphaRuntimeHelper::RemU64
                ))
            )));
            let expected = if op == Operator::Divide {
                input / divisor
            } else {
                input % divisor
            };
            assert_eq!(
                eval_selected(&sel.code, &[(v(1), input), (v(2), divisor)], v(3)).unwrap(),
                expected
            );
        }
    }
}

#[test]
fn wide_128_bit_saturating_arithmetic_executes_signed_and_unsigned() {
    use legalized_operations::LegalizedSaturatingOperator as SatOp;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};

    let v = |id: u64| ValueId::new(id).unwrap();
    let u128_int = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    let i128_int = IntegerType::new(IntegerSign::Signed, 128).unwrap();
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
        b"wide-sat-nonzero",
    );
    let div_op = SatOp::Divide {
        obligation,
        accepted_fact,
    };
    let rem_op = SatOp::Remainder {
        obligation,
        accepted_fact,
    };
    let run_sat_u128 = |op: SatOp, a: u128, b: u128| -> u128 {
        let mut sel = selector();
        sel.set_wide_values(vec![(v(1), 0), (v(2), 2), (v(3), 4)]);
        sel.wide_constant(v(1), IntegerValue::Unsigned(a)).unwrap();
        sel.wide_constant(v(2), IntegerValue::Unsigned(b)).unwrap();
        sel.wide_saturating_binary(op, u128_int, v(3), v(1), v(2))
            .unwrap();
        sel.load_wide_pair(v(3), TEMP1, TEMP2).unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.push(Instruction::Mov(Value(v(4)), TEMP1));
        let mut hi_code = sel.code;
        hi_code.push(Instruction::Mov(Value(v(4)), TEMP2));
        let lo = eval_selected_with_locals(&lo_code, &[], v(4), 6).unwrap();
        let hi = eval_selected_with_locals(&hi_code, &[], v(4), 6).unwrap();
        u128::from(lo) | (u128::from(hi) << 64)
    };
    let run_sat_i128 = |op: SatOp, a: i128, b: i128| -> i128 {
        let mut sel = selector();
        sel.set_wide_values(vec![(v(1), 0), (v(2), 2), (v(3), 4)]);
        sel.wide_constant(v(1), IntegerValue::Signed(a)).unwrap();
        sel.wide_constant(v(2), IntegerValue::Signed(b)).unwrap();
        sel.wide_saturating_binary(op, i128_int, v(3), v(1), v(2))
            .unwrap();
        sel.load_wide_pair(v(3), TEMP1, TEMP2).unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.push(Instruction::Mov(Value(v(4)), TEMP1));
        let mut hi_code = sel.code;
        hi_code.push(Instruction::Mov(Value(v(4)), TEMP2));
        let lo = eval_selected_with_locals(&lo_code, &[], v(4), 6).unwrap();
        let hi = eval_selected_with_locals(&hi_code, &[], v(4), 6).unwrap();
        (u128::from(lo) | (u128::from(hi) << 64)) as i128
    };

    // i128 saturating add & sub.
    for &(a, b) in &[
        (i128::MAX, 1),
        (i128::MAX, i128::MAX),
        (i128::MIN, -1),
        (i128::MIN, i128::MIN),
        (i128::MAX, -1),
        (i128::MIN, 1),
        (1i128 << 63, 1i128 << 63),
        (-42, 100),
    ] {
        assert_eq!(
            run_sat_i128(SatOp::Add, a, b),
            a.saturating_add(b),
            "i128 sat add {a} + {b}"
        );
        assert_eq!(
            run_sat_i128(SatOp::Subtract, a, b),
            a.saturating_sub(b),
            "i128 sat sub {a} - {b}"
        );
    }

    // u128 saturating mul.
    for &(a, b) in &[
        (0u128, u128::MAX),
        (1, u128::MAX),
        (2, u128::MAX),
        (1u128 << 64, 1u128 << 64),
        (1u128 << 64, u128::from(u64::MAX)),
        (1u128 << 65, (1u128 << 63) - 1),
        (1u128 << 65, 1u128 << 63),
        (u128::from(u64::MAX), u128::from(u64::MAX)),
    ] {
        assert_eq!(
            run_sat_u128(SatOp::Multiply, a, b),
            a.saturating_mul(b),
            "u128 sat mul {a} * {b}"
        );
    }

    // i128 saturating mul.
    for &(a, b) in &[
        (0i128, i128::MIN),
        (1, i128::MIN),
        (-1, i128::MIN),
        (2, i128::MIN),
        (-2, i128::MIN),
        (2, i128::MAX),
        (-2, i128::MAX),
        (-3, 7),
        (-3, -7),
        (1i128 << 63, 1i128 << 64),
        (-(1i128 << 63), 1i128 << 64),
        ((1i128 << 63) - 1, 1i128 << 64),
    ] {
        assert_eq!(
            run_sat_i128(SatOp::Multiply, a, b),
            a.saturating_mul(b),
            "i128 sat mul {a} * {b}"
        );
    }

    // u128 & i128 saturating div & rem (including i128::MIN / -1 -> i128::MAX).
    assert_eq!(run_sat_u128(div_op, u128::MAX, 3), u128::MAX / 3);
    assert_eq!(run_sat_u128(rem_op, u128::MAX, 3), u128::MAX % 3);
    assert_eq!(run_sat_i128(div_op, i128::MIN, -1), i128::MAX);
    assert_eq!(run_sat_i128(rem_op, i128::MIN, -1), 0);
    assert_eq!(run_sat_i128(div_op, -100, 7), -14);
    assert_eq!(run_sat_i128(rem_op, -100, 7), -2);
}

#[test]
fn packed_integer_bitcasts_halves_concat_and_wide_bitwise_execute_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as BinOp, PackedIntegerUnaryOperation as UnOp,
    };
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };
    let emit_write_words = |sel: &mut Selector<'_>, place: PlaceId, words: &[u64]| {
        sel.local_address(place).unwrap();
        for (index, &word) in words.iter().enumerate() {
            sel.code.push(Instruction::Imm(TEMP1, word));
            sel.code.push(Instruction::Store(SCRATCH, TEMP1));
            if index + 1 < words.len() {
                sel.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
        }
    };
    let read_words = |code: &[Instruction], dst_slot: usize, count: usize, total_words: usize| {
        (0..count)
            .map(|index| {
                let mut probe = code.to_vec();
                probe.push(Instruction::LocalAddress(dst_slot));
                for _ in 0..index {
                    probe.push(Instruction::Add(SCRATCH, STRIDE));
                }
                probe.push(Instruction::Load(Value(v(90)), SCRATCH));
                eval_selected_with_locals(&probe, &[], v(90), total_words).unwrap()
            })
            .collect::<Vec<_>>()
    };

    // 1. 128-bit -> 256-bit ConcatPair, 256-bit Bitcast, LowHalf, HighHalf.
    {
        let mut sel = selector();
        sel.set_locals(vec![
            (p(1), 0),
            (p(2), 2),
            (p(3), 4),
            (p(4), 8),
            (p(5), 12),
            (p(6), 14),
        ]);
        let left = [0x1122_3344_5566_7788u64, 0x99aa_bbcc_ddee_ff00u64];
        let right = [0x0102_0304_0506_0708u64, 0xf0e0_d0c0_b0a0_9080u64];
        emit_write_words(&mut sel, p(1), &left);
        emit_write_words(&mut sel, p(2), &right);
        sel.packed_integer_binary(p(3), BinOp::ConcatPairU8x16ToU8x32, &arg(p(1)), &arg(p(2)))
            .unwrap();
        sel.packed_integer_unary(p(4), UnOp::BitcastU8x32ToI16x16, &arg(p(3)))
            .unwrap();
        sel.packed_integer_unary(p(5), UnOp::LowHalfI16x16, &arg(p(4)))
            .unwrap();
        sel.packed_integer_unary(p(6), UnOp::HighHalfI16x16, &arg(p(4)))
            .unwrap();
        assert_eq!(
            read_words(&sel.code, 4, 4, 16),
            vec![left[0], left[1], right[0], right[1]]
        );
        assert_eq!(read_words(&sel.code, 12, 2, 16), left.to_vec());
        assert_eq!(read_words(&sel.code, 14, 2, 16), right.to_vec());
    }

    // 2. 256-bit & 512-bit bitwise ops (BitXorU8x32, BitAndNotI16x16, BitOrI64x8).
    {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 8), (p(3), 16)]);
        let a = [
            0xf0f0_f0f0_f0f0_f0f0u64,
            0x0f0f_0f0f_0f0f_0f0fu64,
            0xaaaa_aaaa_aaaa_aaaau64,
            0x5555_5555_5555_5555u64,
            0x1234_5678_9abc_def0u64,
            0xfedc_ba98_7654_3210u64,
            0x00ff_00ff_00ff_00ffu64,
            0xff00_ff00_ff00_ff00u64,
        ];
        let b = [
            0x00ff_00ff_00ff_00ffu64,
            0xff00_ff00_ff00_ff00u64,
            0x0f0f_0f0f_0f0f_0f0fu64,
            0xf0f0_f0f0_f0f0_f0f0u64,
            0x1111_2222_3333_4444u64,
            0x5555_6666_7777_8888u64,
            0xaaaa_bbbb_cccc_ddddu64,
            0xeeee_ffff_0000_1111u64,
        ];
        emit_write_words(&mut sel, p(1), &a);
        emit_write_words(&mut sel, p(2), &b);
        sel.packed_integer_binary(p(3), BinOp::BitXorU8x32, &arg(p(1)), &arg(p(2)))
            .unwrap();
        let expected_xor: Vec<u64> = (0..4).map(|i| a[i] ^ b[i]).collect();
        assert_eq!(read_words(&sel.code, 16, 4, 24), expected_xor);

        let mut sel2 = selector();
        sel2.set_locals(vec![(p(1), 0), (p(2), 8), (p(3), 16)]);
        emit_write_words(&mut sel2, p(1), &a);
        emit_write_words(&mut sel2, p(2), &b);
        sel2.packed_integer_binary(p(3), BinOp::BitAndNotI16x16, &arg(p(1)), &arg(p(2)))
            .unwrap();
        let expected_andnot: Vec<u64> = (0..4).map(|i| (!a[i]) & b[i]).collect();
        assert_eq!(read_words(&sel2.code, 16, 4, 24), expected_andnot);

        let mut sel3 = selector();
        sel3.set_locals(vec![(p(1), 0), (p(2), 8), (p(3), 16)]);
        emit_write_words(&mut sel3, p(1), &a);
        emit_write_words(&mut sel3, p(2), &b);
        sel3.packed_integer_binary(p(3), BinOp::BitOrI64x8, &arg(p(1)), &arg(p(2)))
            .unwrap();
        let expected_or: Vec<u64> = (0..8).map(|i| a[i] | b[i]).collect();
        assert_eq!(read_words(&sel3.code, 16, 8, 24), expected_or);
    }

    // 3. UnpackLowQuadwordsU32x4 / UnpackHighQuadwordsI32x4 + CastU64x2ToU8x16.
    {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4), (p(4), 6)]);
        emit_write_words(&mut sel, p(1), &[0x1111u64, 0x2222u64]);
        emit_write_words(&mut sel, p(2), &[0x3333u64, 0x4444u64]);
        sel.packed_integer_binary(p(3), BinOp::UnpackLowQuadwordsU32x4, &arg(p(1)), &arg(p(2)))
            .unwrap();
        sel.packed_integer_unary(p(4), UnOp::CastU64x2ToU8x16, &arg(p(3)))
            .unwrap();
        assert_eq!(read_words(&sel.code, 6, 2, 8), vec![0x1111u64, 0x3333u64]);
    }
}

#[test]
fn packed_integer_lane_binary_ops_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::PackedIntegerBinaryOperation as BinOp;
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };
    let run_16 = |op: BinOp, a: [u8; 16], b: [u8; 16]| -> [u8; 16] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4)]);
        for (place, bytes) in [(p(1), a), (p(2), b)] {
            let lo = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
            let hi = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
            sel.local_address(place).unwrap();
            sel.code.extend([
                Instruction::Imm(TEMP1, lo),
                Instruction::Imm(TEMP2, hi),
                Instruction::Store(SCRATCH, TEMP1),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
        }
        sel.packed_integer_binary(p(3), op, &arg(p(1)), &arg(p(2)))
            .unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let lo = eval_selected_with_locals(&lo_code, &[], v(90), 6).unwrap();
        let hi = eval_selected_with_locals(&hi_code, &[], v(90), 6).unwrap();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&lo.to_le_bytes());
        out[8..16].copy_from_slice(&hi.to_le_bytes());
        out
    };

    // 1. SaturatingAddI8x16, SaturatingSubU8x16, AvgU8x16.
    let a8: [u8; 16] = [
        120, 200, 128, 10, 0, 255, 1, 2, 127, 128, 50, 200, 3, 4, 5, 6,
    ];
    let b8: [u8; 16] = [20, 200, 128, 30, 1, 1, 2, 1, 1, 255, 60, 100, 3, 5, 4, 6];
    let sat_add_i8 = run_16(BinOp::SaturatingAddI8x16, a8, b8);
    let sat_sub_u8 = run_16(BinOp::SaturatingSubU8x16, a8, b8);
    let avg_u8 = run_16(BinOp::AvgU8x16, a8, b8);
    for i in 0..16 {
        assert_eq!(
            sat_add_i8[i] as i8,
            (a8[i] as i8).saturating_add(b8[i] as i8)
        );
        assert_eq!(sat_sub_u8[i], a8[i].saturating_sub(b8[i]));
        assert_eq!(
            avg_u8[i],
            ((u16::from(a8[i]) + u16::from(b8[i]) + 1) >> 1) as u8
        );
    }

    // 2. 16-bit lanes: WrappingMulI16x8, SaturatingAddI16x8, AbsDiffI16x8, CmpGeU16x8, MinI16x8, MaxU16x8.
    let a16: [i16; 8] = [30000, -30000, 0, 100, -5, 32767, -32768, 42];
    let b16: [i16; 8] = [10000, -10000, 0, -50, 5, 1, -1, 42];
    let mut a16_bytes = [0u8; 16];
    let mut b16_bytes = [0u8; 16];
    for i in 0..8 {
        a16_bytes[2 * i..2 * i + 2].copy_from_slice(&a16[i].to_le_bytes());
        b16_bytes[2 * i..2 * i + 2].copy_from_slice(&b16[i].to_le_bytes());
    }
    let mul_i16 = run_16(BinOp::WrappingMulI16x8, a16_bytes, b16_bytes);
    let sat_i16 = run_16(BinOp::SaturatingAddI16x8, a16_bytes, b16_bytes);
    let abs_i16 = run_16(BinOp::AbsDiffI16x8, a16_bytes, b16_bytes);
    let ge_u16 = run_16(BinOp::CmpGeU16x8, a16_bytes, b16_bytes);
    let min_i16 = run_16(BinOp::MinI16x8, a16_bytes, b16_bytes);
    let max_u16 = run_16(BinOp::MaxU16x8, a16_bytes, b16_bytes);
    for i in 0..8 {
        let r = |buf: [u8; 16]| i16::from_le_bytes([buf[2 * i], buf[2 * i + 1]]);
        assert_eq!(r(mul_i16), a16[i].wrapping_mul(b16[i]));
        assert_eq!(r(sat_i16), a16[i].saturating_add(b16[i]));
        assert_eq!(
            r(abs_i16) as u16,
            (i32::from(a16[i]) - i32::from(b16[i])).unsigned_abs() as u16
        );
        assert_eq!(
            r(ge_u16) as u16,
            if (a16[i] as u16) >= (b16[i] as u16) {
                u16::MAX
            } else {
                0
            }
        );
        assert_eq!(r(min_i16), a16[i].min(b16[i]));
        assert_eq!(r(max_u16) as u16, (a16[i] as u16).max(b16[i] as u16));
    }

    // 3. 32-bit & 64-bit lanes: WrappingSubI32x4, CmpGtI32x4, WrappingAddU64x2, CmpGtI64x2.
    let a32: [i32; 4] = [i32::MIN, i32::MAX, -10, 42];
    let b32: [i32; 4] = [1, -1, -20, 42];
    let mut a32_bytes = [0u8; 16];
    let mut b32_bytes = [0u8; 16];
    for i in 0..4 {
        a32_bytes[4 * i..4 * i + 4].copy_from_slice(&a32[i].to_le_bytes());
        b32_bytes[4 * i..4 * i + 4].copy_from_slice(&b32[i].to_le_bytes());
    }
    let sub_i32 = run_16(BinOp::WrappingSubI32x4, a32_bytes, b32_bytes);
    let gt_i32 = run_16(BinOp::CmpGtI32x4, a32_bytes, b32_bytes);
    for i in 0..4 {
        let r = |buf: [u8; 16]| i32::from_le_bytes(buf[4 * i..4 * i + 4].try_into().unwrap());
        assert_eq!(r(sub_i32), a32[i].wrapping_sub(b32[i]));
        assert_eq!(r(gt_i32), if a32[i] > b32[i] { -1 } else { 0 });
    }
    let gt_i64 = run_16(BinOp::CmpGtI64x2, a32_bytes, b32_bytes);
    for i in 0..2 {
        let a64 = i64::from_le_bytes(a32_bytes[8 * i..8 * i + 8].try_into().unwrap());
        let b64 = i64::from_le_bytes(b32_bytes[8 * i..8 * i + 8].try_into().unwrap());
        let got = i64::from_le_bytes(gt_i64[8 * i..8 * i + 8].try_into().unwrap());
        assert_eq!(got, if a64 > b64 { -1 } else { 0 });
    }
}

#[test]
fn packed_integer_unary_movemask_abs_shifts_and_reduce_execute_on_alpha_vm() {
    use semantic_vocabulary::PackedIntegerUnaryOperation as UnOp;
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };
    let run_unary_16 = |op: UnOp, input: [u8; 16]| -> [u8; 16] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2)]);
        let lo = u64::from_le_bytes(input[0..8].try_into().unwrap());
        let hi = u64::from_le_bytes(input[8..16].try_into().unwrap());
        sel.local_address(p(1)).unwrap();
        sel.code.extend([
            Instruction::Imm(TEMP1, lo),
            Instruction::Imm(TEMP2, hi),
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        sel.packed_integer_unary(p(2), op, &arg(p(1))).unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(2),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(2),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let rlo = eval_selected_with_locals(&lo_code, &[], v(90), 4).unwrap();
        let rhi = eval_selected_with_locals(&hi_code, &[], v(90), 4).unwrap();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&rlo.to_le_bytes());
        out[8..16].copy_from_slice(&rhi.to_le_bytes());
        out
    };

    // 1. MovemaskU32x4 and MovemaskU64x2.
    let mut u32_bytes = [0u8; 16];
    let lanes32: [i32; 4] = [-1, 0, i32::MIN, 42];
    for i in 0..4 {
        u32_bytes[4 * i..4 * i + 4].copy_from_slice(&lanes32[i].to_le_bytes());
    }
    let mm32 = run_unary_16(UnOp::MovemaskU32x4, u32_bytes);
    assert_eq!(u32::from_le_bytes(mm32[0..4].try_into().unwrap()), 0b0101);
    let mm64 = run_unary_16(UnOp::MovemaskU64x2, u32_bytes);
    assert_eq!(u32::from_le_bytes(mm64[0..4].try_into().unwrap()), 0b00);

    // 2. AbsI16x8 and ShiftRightArithmeticI16x8.
    let lanes16: [i16; 8] = [-1, -2, -3, -32768, 0, 1, 7, 32767];
    let mut i16_bytes = [0u8; 16];
    for i in 0..8 {
        i16_bytes[2 * i..2 * i + 2].copy_from_slice(&lanes16[i].to_le_bytes());
    }
    let abs16 = run_unary_16(UnOp::AbsI16x8, i16_bytes);
    let sra16 = run_unary_16(UnOp::ShiftRightArithmeticI16x8 { count: 1 }, i16_bytes);
    let shl16 = run_unary_16(UnOp::ShiftLeftI16x8 { count: 3 }, i16_bytes);
    for i in 0..8 {
        let r = |buf: [u8; 16]| i16::from_le_bytes([buf[2 * i], buf[2 * i + 1]]);
        assert_eq!(r(abs16), lanes16[i].wrapping_abs());
        assert_eq!(r(sra16), lanes16[i] >> 1);
        assert_eq!(r(shl16), lanes16[i].wrapping_shl(3));
    }

    // 3. ShiftLeftU64x2 and ShiftRightLogicalU64x2.
    let lanes64: [u64; 2] = [0x8000_0000_0000_0001u64, 0x0123_4567_89ab_cdefu64];
    let mut u64_bytes = [0u8; 16];
    u64_bytes[0..8].copy_from_slice(&lanes64[0].to_le_bytes());
    u64_bytes[8..16].copy_from_slice(&lanes64[1].to_le_bytes());
    let shl64 = run_unary_16(UnOp::ShiftLeftU64x2 { count: 5 }, u64_bytes);
    let shr64 = run_unary_16(UnOp::ShiftRightLogicalU64x2 { count: 5 }, u64_bytes);
    for i in 0..2 {
        assert_eq!(
            u64::from_le_bytes(shl64[8 * i..8 * i + 8].try_into().unwrap()),
            lanes64[i] << 5
        );
        assert_eq!(
            u64::from_le_bytes(shr64[8 * i..8 * i + 8].try_into().unwrap()),
            lanes64[i] >> 5
        );
    }

    // 4. ReduceAddI16x8, ReduceMinI16x8, ReduceMaxU16x8, ReduceMinI32x4, ReduceMaxU32x4.
    let r_add16 = run_unary_16(UnOp::ReduceAddI16x8, i16_bytes);
    let r_min16 = run_unary_16(UnOp::ReduceMinI16x8, i16_bytes);
    let r_max_u16 = run_unary_16(UnOp::ReduceMaxU16x8, i16_bytes);
    assert_eq!(
        i16::from_le_bytes([r_add16[0], r_add16[1]]),
        lanes16.iter().copied().fold(0i16, i16::wrapping_add)
    );
    assert_eq!(
        i16::from_le_bytes([r_min16[0], r_min16[1]]),
        lanes16.iter().copied().min().unwrap()
    );
    assert_eq!(
        u16::from_le_bytes([r_max_u16[0], r_max_u16[1]]),
        lanes16.iter().map(|&x| x as u16).max().unwrap()
    );
    let r_min32 = run_unary_16(UnOp::ReduceMinI32x4, u32_bytes);
    let r_max_u32 = run_unary_16(UnOp::ReduceMaxU32x4, u32_bytes);
    assert_eq!(
        i32::from_le_bytes(r_min32[0..4].try_into().unwrap()),
        i32::MIN
    );
    assert_eq!(
        u32::from_le_bytes(r_max_u32[0..4].try_into().unwrap()),
        u32::MAX
    );
}

#[test]
fn packed_integer_unpack_widen_narrow_and_byte_shifts_execute_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as BinOp, PackedIntegerUnaryOperation as UnOp,
    };
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };
    let run_unary_16 = |op: UnOp, input: [u8; 16]| -> [u8; 16] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2)]);
        let lo = u64::from_le_bytes(input[0..8].try_into().unwrap());
        let hi = u64::from_le_bytes(input[8..16].try_into().unwrap());
        sel.local_address(p(1)).unwrap();
        sel.code.extend([
            Instruction::Imm(TEMP1, lo),
            Instruction::Imm(TEMP2, hi),
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        sel.packed_integer_unary(p(2), op, &arg(p(1))).unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(2),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(2),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let rlo = eval_selected_with_locals(&lo_code, &[], v(90), 4).unwrap();
        let rhi = eval_selected_with_locals(&hi_code, &[], v(90), 4).unwrap();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&rlo.to_le_bytes());
        out[8..16].copy_from_slice(&rhi.to_le_bytes());
        out
    };
    let run_bin_16 = |op: BinOp, a: [u8; 16], b: [u8; 16]| -> [u8; 16] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4)]);
        for (place, bytes) in [(p(1), a), (p(2), b)] {
            let lo = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
            let hi = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
            sel.local_address(place).unwrap();
            sel.code.extend([
                Instruction::Imm(TEMP1, lo),
                Instruction::Imm(TEMP2, hi),
                Instruction::Store(SCRATCH, TEMP1),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
        }
        sel.packed_integer_binary(p(3), op, &arg(p(1)), &arg(p(2)))
            .unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let rlo = eval_selected_with_locals(&lo_code, &[], v(90), 6).unwrap();
        let rhi = eval_selected_with_locals(&hi_code, &[], v(90), 6).unwrap();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&rlo.to_le_bytes());
        out[8..16].copy_from_slice(&rhi.to_le_bytes());
        out
    };

    // 1. WidenU8x4ToI16x8, WidenHighI16x8ToI32x4, NarrowI16x8ToU8x8Saturating.
    let src_u8: [u8; 16] = [10, 200, 3, 255, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let widened_u8x4 = run_unary_16(UnOp::WidenU8x4ToI16x8, src_u8);
    let expected_widen: [i16; 8] = [10, 200, 3, 255, 0, 0, 0, 0];
    for i in 0..8 {
        assert_eq!(
            i16::from_le_bytes([widened_u8x4[2 * i], widened_u8x4[2 * i + 1]]),
            expected_widen[i]
        );
    }
    let src_i16: [i16; 8] = [-50, 0, 100, 300, -1, 127, 256, 32767];
    let mut src_i16_bytes = [0u8; 16];
    for i in 0..8 {
        src_i16_bytes[2 * i..2 * i + 2].copy_from_slice(&src_i16[i].to_le_bytes());
    }
    let narrowed = run_unary_16(UnOp::NarrowI16x8ToU8x8Saturating, src_i16_bytes);
    assert_eq!(&narrowed[0..8], &[0, 0, 100, 255, 0, 127, 255, 255]);
    let widen_hi = run_unary_16(UnOp::WidenHighI16x8ToI32x4, src_i16_bytes);
    for i in 0..4 {
        assert_eq!(
            i32::from_le_bytes(widen_hi[4 * i..4 * i + 4].try_into().unwrap()),
            i32::from(src_i16[4 + i])
        );
    }

    // 2. ShiftLeftBytesU8x16 and ShiftRightBytesU8x16.
    let shl3 = run_unary_16(UnOp::ShiftLeftBytesU8x16 { count: 3 }, src_u8);
    assert_eq!(&shl3[0..3], &[0, 0, 0]);
    assert_eq!(&shl3[3..16], &src_u8[0..13]);
    let shr5 = run_unary_16(UnOp::ShiftRightBytesU8x16 { count: 5 }, src_u8);
    assert_eq!(&shr5[0..11], &src_u8[5..16]);
    assert_eq!(&shr5[11..16], &[0, 0, 0, 0, 0]);

    // 3. UnpackLowBytesU8x16, UnpackHighWordsU8x16, ConcatU8x8.
    let a: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
    let b: [u8; 16] = [
        100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115,
    ];
    let unpack_lo = run_bin_16(BinOp::UnpackLowBytesU8x16, a, b);
    assert_eq!(
        unpack_lo,
        [
            0, 100, 1, 101, 2, 102, 3, 103, 4, 104, 5, 105, 6, 106, 7, 107
        ]
    );
    let unpack_hi_w = run_bin_16(BinOp::UnpackHighWordsU8x16, a, b);
    assert_eq!(
        unpack_hi_w,
        [
            8, 9, 108, 109, 10, 11, 110, 111, 12, 13, 112, 113, 14, 15, 114, 115
        ]
    );
    let concat = run_bin_16(BinOp::ConcatU8x8, a, b);
    assert_eq!(&concat[0..8], &a[0..8]);
    assert_eq!(&concat[8..16], &b[0..8]);
}

#[test]
fn packed_integer_mul_high_pack_narrow_and_widen_arith_execute_on_alpha_vm() {
    use semantic_vocabulary::PackedIntegerBinaryOperation as BinOp;
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };
    let run_bin_16 = |op: BinOp, a: [u8; 16], b: [u8; 16]| -> [u8; 16] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4)]);
        for (place, bytes) in [(p(1), a), (p(2), b)] {
            let lo = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
            let hi = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
            sel.local_address(place).unwrap();
            sel.code.extend([
                Instruction::Imm(TEMP1, lo),
                Instruction::Imm(TEMP2, hi),
                Instruction::Store(SCRATCH, TEMP1),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
        }
        sel.packed_integer_binary(p(3), op, &arg(p(1)), &arg(p(2)))
            .unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let rlo = eval_selected_with_locals(&lo_code, &[], v(90), 6).unwrap();
        let rhi = eval_selected_with_locals(&hi_code, &[], v(90), 6).unwrap();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&rlo.to_le_bytes());
        out[8..16].copy_from_slice(&rhi.to_le_bytes());
        out
    };

    // 1. MulHighI16x8, MulHighU16x8, MulHighRoundScaleI16x8 (incl. MIN * MIN -> MAX), SubHalvingU16x8.
    let a16: [i16; 8] = [-32768, 32767, -1000, 1000, -1, 0, 16384, -16384];
    let b16: [i16; 8] = [-32768, 32767, 2000, -2000, 1, 500, 16384, 16384];
    let mut a16_b = [0u8; 16];
    let mut b16_b = [0u8; 16];
    for i in 0..8 {
        a16_b[2 * i..2 * i + 2].copy_from_slice(&a16[i].to_le_bytes());
        b16_b[2 * i..2 * i + 2].copy_from_slice(&b16[i].to_le_bytes());
    }
    let mh_i16 = run_bin_16(BinOp::MulHighI16x8, a16_b, b16_b);
    let mh_u16 = run_bin_16(BinOp::MulHighU16x8, a16_b, b16_b);
    let mhrs = run_bin_16(BinOp::MulHighRoundScaleI16x8, a16_b, b16_b);
    let subh = run_bin_16(BinOp::SubHalvingU16x8, a16_b, b16_b);
    let madd = run_bin_16(BinOp::MulAddWordsToI32x4, a16_b, b16_b);
    for i in 0..8 {
        let r = |buf: [u8; 16]| i16::from_le_bytes([buf[2 * i], buf[2 * i + 1]]);
        assert_eq!(
            r(mh_i16),
            ((i32::from(a16[i]) * i32::from(b16[i])) >> 16) as i16
        );
        assert_eq!(
            r(mh_u16) as u16,
            ((u32::from(a16[i] as u16) * u32::from(b16[i] as u16)) >> 16) as u16
        );
        let expected_mhrs = ((((i32::from(a16[i]) * i32::from(b16[i])) >> 14) + 1) >> 1)
            .clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
        assert_eq!(r(mhrs), expected_mhrs);
        assert_eq!(
            r(subh) as u16,
            ((i32::from(a16[i] as u16) - i32::from(b16[i] as u16)) >> 1) as u16
        );
    }
    for i in 0..4 {
        let got = i32::from_le_bytes(madd[4 * i..4 * i + 4].try_into().unwrap());
        let expected = i32::from(a16[2 * i]) * i32::from(b16[2 * i])
            + i32::from(a16[2 * i + 1]) * i32::from(b16[2 * i + 1]);
        assert_eq!(got, expected);
    }

    // 2. PackI32x4PairToI16x8Saturating, NarrowPairI16x8ToU8x16Saturating, WidenAddHighU8x16ToI16x8, WidenMulU8x8ToU16x8.
    let a32: [i32; 4] = [i32::MIN, i32::MAX, -100, 100];
    let b32: [i32; 4] = [40000, -40000, 0, 32767];
    let mut a32_b = [0u8; 16];
    let mut b32_b = [0u8; 16];
    for i in 0..4 {
        a32_b[4 * i..4 * i + 4].copy_from_slice(&a32[i].to_le_bytes());
        b32_b[4 * i..4 * i + 4].copy_from_slice(&b32[i].to_le_bytes());
    }
    let packed_i16 = run_bin_16(BinOp::PackI32x4PairToI16x8Saturating, a32_b, b32_b);
    let expected_pack: [i16; 8] = [i16::MIN, i16::MAX, -100, 100, i16::MAX, i16::MIN, 0, 32767];
    for i in 0..8 {
        assert_eq!(
            i16::from_le_bytes([packed_i16[2 * i], packed_i16[2 * i + 1]]),
            expected_pack[i]
        );
    }
    let narrow_pair = run_bin_16(BinOp::NarrowPairI16x8ToU8x16Saturating, a16_b, b16_b);
    for i in 0..8 {
        assert_eq!(narrow_pair[i], a16[i].clamp(0, 255) as u8);
        assert_eq!(narrow_pair[8 + i], b16[i].clamp(0, 255) as u8);
    }
    let u8_a: [u8; 16] = [
        1, 2, 3, 4, 5, 6, 7, 8, 200, 201, 202, 203, 204, 205, 206, 207,
    ];
    let u8_b: [u8; 16] = [
        10, 20, 30, 40, 50, 60, 70, 80, 100, 100, 100, 100, 100, 100, 100, 100,
    ];
    let wadd_hi = run_bin_16(BinOp::WidenAddHighU8x16ToI16x8, u8_a, u8_b);
    let wmul = run_bin_16(BinOp::WidenMulU8x8ToU16x8, u8_a, u8_b);
    for i in 0..8 {
        assert_eq!(
            i16::from_le_bytes([wadd_hi[2 * i], wadd_hi[2 * i + 1]]),
            i16::from(u8_a[8 + i]) + i16::from(u8_b[8 + i])
        );
        assert_eq!(
            u16::from_le_bytes([wmul[2 * i], wmul[2 * i + 1]]),
            u16::from(u8_a[i]) * u16::from(u8_b[i])
        );
    }
}

#[test]
fn packed_integer_rounding_shift_shuffle_dot_and_mul_add_bytes_execute_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as BinOp, PackedIntegerUnaryOperation as UnOp,
    };
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };
    let run_unary_16 = |op: UnOp, input: [u8; 16]| -> [u8; 16] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2)]);
        let lo = u64::from_le_bytes(input[0..8].try_into().unwrap());
        let hi = u64::from_le_bytes(input[8..16].try_into().unwrap());
        sel.local_address(p(1)).unwrap();
        sel.code.extend([
            Instruction::Imm(TEMP1, lo),
            Instruction::Imm(TEMP2, hi),
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Store(SCRATCH, TEMP2),
        ]);
        sel.packed_integer_unary(p(2), op, &arg(p(1))).unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(2),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(2),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let rlo = eval_selected_with_locals(&lo_code, &[], v(90), 4).unwrap();
        let rhi = eval_selected_with_locals(&hi_code, &[], v(90), 4).unwrap();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&rlo.to_le_bytes());
        out[8..16].copy_from_slice(&rhi.to_le_bytes());
        out
    };
    let run_bin_16 = |op: BinOp, a: [u8; 16], b: [u8; 16]| -> [u8; 16] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4)]);
        for (place, bytes) in [(p(1), a), (p(2), b)] {
            let lo = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
            let hi = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
            sel.local_address(place).unwrap();
            sel.code.extend([
                Instruction::Imm(TEMP1, lo),
                Instruction::Imm(TEMP2, hi),
                Instruction::Store(SCRATCH, TEMP1),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
        }
        sel.packed_integer_binary(p(3), op, &arg(p(1)), &arg(p(2)))
            .unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let rlo = eval_selected_with_locals(&lo_code, &[], v(90), 6).unwrap();
        let rhi = eval_selected_with_locals(&hi_code, &[], v(90), 6).unwrap();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&rlo.to_le_bytes());
        out[8..16].copy_from_slice(&rhi.to_le_bytes());
        out
    };

    // 1. ShuffleU32x4 and RoundingShiftRightArithmeticI32x4.
    let lanes32: [i32; 4] = [10, -7, 100, -100];
    let mut b32 = [0u8; 16];
    for i in 0..4 {
        b32[4 * i..4 * i + 4].copy_from_slice(&lanes32[i].to_le_bytes());
    }
    // control = 0b00_01_10_11 -> [3, 2, 1, 0] (reverse lanes).
    let shuf = run_unary_16(
        UnOp::ShuffleU32x4 {
            control: 0b00_01_10_11,
        },
        b32,
    );
    for i in 0..4 {
        assert_eq!(
            i32::from_le_bytes(shuf[4 * i..4 * i + 4].try_into().unwrap()),
            lanes32[3 - i]
        );
    }
    let rsra = run_unary_16(UnOp::RoundingShiftRightArithmeticI32x4 { count: 2 }, b32);
    for i in 0..4 {
        assert_eq!(
            i32::from_le_bytes(rsra[4 * i..4 * i + 4].try_into().unwrap()),
            ((i64::from(lanes32[i]) + 2) >> 2) as i32
        );
    }

    // 2. WidenDupU8x4ToI16x8 and RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating.
    let src_u8: [u8; 16] = [11, 22, 33, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let dup = run_unary_16(UnOp::WidenDupU8x4ToI16x8, src_u8);
    let expected_dup: [i16; 8] = [11, 11, 22, 22, 33, 33, 44, 44];
    for i in 0..8 {
        assert_eq!(
            i16::from_le_bytes([dup[2 * i], dup[2 * i + 1]]),
            expected_dup[i]
        );
    }
    let lanes16: [i16; 8] = [-10, 0, 3, 5, 1020, 2000, -1, 512];
    let mut b16 = [0u8; 16];
    for i in 0..8 {
        b16[2 * i..2 * i + 2].copy_from_slice(&lanes16[i].to_le_bytes());
    }
    let rsrn = run_unary_16(
        UnOp::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count: 2 },
        b16,
    );
    for i in 0..8 {
        let expected = ((i32::from(lanes16[i]) + 2) >> 2).clamp(0, 255) as u8;
        assert_eq!(rsrn[i], expected);
    }

    // 3. UdotU8x16ToU32x4 and MulAddBytesU8x16I8x16SaturatingToI16x8.
    let u_a: [u8; 16] = [255, 255, 1, 2, 3, 4, 5, 6, 10, 20, 30, 40, 255, 255, 0, 1];
    let i_b: [u8; 16] = [127, 127, 255, 2, 1, 1, 1, 1, 2, 3, 4, 5, 128, 128, 10, 20];
    let udot = run_bin_16(BinOp::UdotU8x16ToU32x4, u_a, i_b);
    for g in 0..4 {
        let expected: u32 = (0..4)
            .map(|k| u32::from(u_a[4 * g + k]) * u32::from(i_b[4 * g + k]))
            .sum();
        assert_eq!(
            u32::from_le_bytes(udot[4 * g..4 * g + 4].try_into().unwrap()),
            expected
        );
    }
    let pmadd = run_bin_16(BinOp::MulAddBytesU8x16I8x16SaturatingToI16x8, u_a, i_b);
    for i in 0..8 {
        let s = i32::from(u_a[2 * i]) * i32::from(i_b[2 * i] as i8)
            + i32::from(u_a[2 * i + 1]) * i32::from(i_b[2 * i + 1] as i8);
        let expected = s.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
        assert_eq!(
            i16::from_le_bytes([pmadd[2 * i], pmadd[2 * i + 1]]),
            expected
        );
    }
}

#[test]
fn packed_integer_final_13_ops_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as BinOp, PackedIntegerUnaryOperation as UnOp,
    };
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };
    let run_bin_16 = |op: BinOp, a: [u8; 16], b: [u8; 16]| -> [u8; 16] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4)]);
        for (place, bytes) in [(p(1), a), (p(2), b)] {
            let lo = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
            let hi = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
            sel.local_address(place).unwrap();
            sel.code.extend([
                Instruction::Imm(TEMP1, lo),
                Instruction::Imm(TEMP2, hi),
                Instruction::Store(SCRATCH, TEMP1),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
        }
        sel.packed_integer_binary(p(3), op, &arg(p(1)), &arg(p(2)))
            .unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(4),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let rlo = eval_selected_with_locals(&lo_code, &[], v(90), 6).unwrap();
        let rhi = eval_selected_with_locals(&hi_code, &[], v(90), 6).unwrap();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&rlo.to_le_bytes());
        out[8..16].copy_from_slice(&rhi.to_le_bytes());
        out
    };

    // 1. Deinterleave3U8x16 followed by Interleave3U8x16 round-trips 48 bytes.
    {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 6), (p(3), 12)]);
        let input: [u8; 48] = std::array::from_fn(|i| (i * 3 + 7) as u8);
        sel.local_address(p(1)).unwrap();
        for w in 0..6 {
            let word = u64::from_le_bytes(input[w * 8..(w + 1) * 8].try_into().unwrap());
            sel.code.push(Instruction::Imm(TEMP1, word));
            sel.code.push(Instruction::Store(SCRATCH, TEMP1));
            if w + 1 < 6 {
                sel.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
        }
        sel.packed_integer_unary(p(2), UnOp::Deinterleave3U8x16, &arg(p(1)))
            .unwrap();
        sel.packed_integer_unary(p(3), UnOp::Interleave3U8x16, &arg(p(2)))
            .unwrap();
        let mut roundtrip = [0u8; 48];
        for w in 0..6 {
            let mut probe = sel.code.clone();
            probe.push(Instruction::LocalAddress(12));
            for _ in 0..w {
                probe.push(Instruction::Add(SCRATCH, STRIDE));
            }
            probe.push(Instruction::Load(Value(v(90)), SCRATCH));
            let word = eval_selected_with_locals(&probe, &[], v(90), 18).unwrap();
            roundtrip[w * 8..(w + 1) * 8].copy_from_slice(&word.to_le_bytes());
        }
        assert_eq!(roundtrip, input);
    }

    // 2. ShuffleI16x8, AlignRightBytesU8x16, ShiftLanesI16x8, ShiftLanesU16x8.
    let a16: [i16; 8] = [1, 2, 3, -8, -1, 0x1234, -32768, 100];
    let b16: [i16; 8] = [2, -1, 16, -2, -20, 4, -16, 0];
    let mut a16_b = [0u8; 16];
    let mut b16_b = [0u8; 16];
    for i in 0..8 {
        a16_b[2 * i..2 * i + 2].copy_from_slice(&a16[i].to_le_bytes());
        b16_b[2 * i..2 * i + 2].copy_from_slice(&b16[i].to_le_bytes());
    }
    let shuf16 = run_bin_16(
        BinOp::ShuffleI16x8 {
            lanes: [0, 8, 1, 9, 7, 15, 3, 11],
        },
        a16_b,
        b16_b,
    );
    let expected_shuf = [
        a16[0], b16[0], a16[1], b16[1], a16[7], b16[7], a16[3], b16[3],
    ];
    for i in 0..8 {
        assert_eq!(
            i16::from_le_bytes([shuf16[2 * i], shuf16[2 * i + 1]]),
            expected_shuf[i]
        );
    }

    let align5 = run_bin_16(BinOp::AlignRightBytesU8x16 { count: 5 }, a16_b, b16_b);
    for i in 0..16 {
        let expected = if i + 5 < 16 {
            b16_b[i + 5]
        } else {
            a16_b[i + 5 - 16]
        };
        assert_eq!(align5[i], expected);
    }

    let sh_i16 = run_bin_16(BinOp::ShiftLanesI16x8, a16_b, b16_b);
    let sh_u16 = run_bin_16(BinOp::ShiftLanesU16x8, a16_b, b16_b);
    for i in 0..8 {
        let shift = (b16[i] as u16 as u8) as i8;
        let exp_i = if shift >= 0 {
            if shift >= 16 {
                0
            } else {
                ((a16[i] as u16) << shift) as i16
            }
        } else {
            let r = -(shift as i32);
            if r >= 16 { a16[i] >> 15 } else { a16[i] >> r }
        };
        let exp_u = if shift >= 0 {
            if shift >= 16 {
                0
            } else {
                (a16[i] as u16) << shift
            }
        } else {
            let r = -(shift as i32);
            if r >= 16 { 0 } else { (a16[i] as u16) >> r }
        };
        assert_eq!(
            i16::from_le_bytes([sh_i16[2 * i], sh_i16[2 * i + 1]]),
            exp_i
        );
        assert_eq!(
            u16::from_le_bytes([sh_u16[2 * i], sh_u16[2 * i + 1]]),
            exp_u
        );
    }

    // 3. ClmulStepU64x2: clmul64(a_lo, b_lo) ^ clmul64(a_hi, b_hi).
    let clmul64 = |x: u64, y: u64| -> u128 {
        let mut p = 0u128;
        for bit in 0..64 {
            if ((y >> bit) & 1) != 0 {
                p ^= u128::from(x) << bit;
            }
        }
        p
    };
    let a_lo = 0x8000_0000_0000_0003u64;
    let a_hi = 0x0123_4567_89ab_cdefu64;
    let b_lo = 0x0000_0000_0000_0005u64;
    let b_hi = 0xfedc_ba98_7654_3211u64;
    let mut cl_a = [0u8; 16];
    let mut cl_b = [0u8; 16];
    cl_a[0..8].copy_from_slice(&a_lo.to_le_bytes());
    cl_a[8..16].copy_from_slice(&a_hi.to_le_bytes());
    cl_b[0..8].copy_from_slice(&b_lo.to_le_bytes());
    cl_b[8..16].copy_from_slice(&b_hi.to_le_bytes());
    let cl_out = run_bin_16(BinOp::ClmulStepU64x2, cl_a, cl_b);
    let expected_cl = clmul64(a_lo, b_lo) ^ clmul64(a_hi, b_hi);
    assert_eq!(u128::from_le_bytes(cl_out), expected_cl);

    // 4. BroadcastPairI16x4ToI16x16 & Permute2x128I16x16.
    {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 1), (p(3), 2), (p(4), 6)]);
        sel.local_address(p(1)).unwrap();
        sel.code.extend([
            Instruction::Imm(TEMP1, 0x1111_2222_3333_4444u64),
            Instruction::Store(SCRATCH, TEMP1),
        ]);
        sel.local_address(p(2)).unwrap();
        sel.code.extend([
            Instruction::Imm(TEMP1, 0x5555_6666_7777_8888u64),
            Instruction::Store(SCRATCH, TEMP1),
        ]);
        sel.packed_integer_binary(
            p(3),
            BinOp::BroadcastPairI16x4ToI16x16,
            &arg(p(1)),
            &arg(p(2)),
        )
        .unwrap();
        // Permute2x128 with imm = 0x81: low half = left high (1), high half = zero (8).
        sel.packed_integer_binary(
            p(4),
            BinOp::Permute2x128I16x16 { imm: 0x81 },
            &arg(p(3)),
            &arg(p(3)),
        )
        .unwrap();
        let read_w = |slot: usize, idx: usize| {
            let mut probe = sel.code.clone();
            probe.push(Instruction::LocalAddress(slot));
            for _ in 0..idx {
                probe.push(Instruction::Add(SCRATCH, STRIDE));
            }
            probe.push(Instruction::Load(Value(v(90)), SCRATCH));
            eval_selected_with_locals(&probe, &[], v(90), 10).unwrap()
        };
        assert_eq!(read_w(2, 0), 0x1111_2222_3333_4444u64);
        assert_eq!(read_w(2, 1), 0x1111_2222_3333_4444u64);
        assert_eq!(read_w(2, 2), 0x5555_6666_7777_8888u64);
        assert_eq!(read_w(2, 3), 0x5555_6666_7777_8888u64);
        assert_eq!(read_w(6, 0), 0x5555_6666_7777_8888u64);
        assert_eq!(read_w(6, 1), 0x5555_6666_7777_8888u64);
        assert_eq!(read_w(6, 2), 0);
        assert_eq!(read_w(6, 3), 0);
    }
}

#[test]
fn packed_integer_ternary_all_10_ops_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::PackedIntegerTernaryOperation as TernOp;
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };
    let run_tern_16 = |op: TernOp, a: [u8; 16], b: [u8; 16], c: [u8; 16]| -> [u8; 16] {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 2), (p(3), 4), (p(4), 6)]);
        for (place, bytes) in [(p(1), a), (p(2), b), (p(3), c)] {
            let lo = u64::from_le_bytes(bytes[0..8].try_into().unwrap());
            let hi = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
            sel.local_address(place).unwrap();
            sel.code.extend([
                Instruction::Imm(TEMP1, lo),
                Instruction::Imm(TEMP2, hi),
                Instruction::Store(SCRATCH, TEMP1),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, TEMP2),
            ]);
        }
        sel.packed_integer_ternary(p(4), op, &arg(p(1)), &arg(p(2)), &arg(p(3)))
            .unwrap();
        let mut lo_code = sel.code.clone();
        lo_code.extend([
            Instruction::LocalAddress(6),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let mut hi_code = sel.code;
        hi_code.extend([
            Instruction::LocalAddress(6),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(Value(v(90)), SCRATCH),
        ]);
        let rlo = eval_selected_with_locals(&lo_code, &[], v(90), 8).unwrap();
        let rhi = eval_selected_with_locals(&hi_code, &[], v(90), 8).unwrap();
        let mut out = [0u8; 16];
        out[0..8].copy_from_slice(&rlo.to_le_bytes());
        out[8..16].copy_from_slice(&rhi.to_le_bytes());
        out
    };

    // 1. TableLookup2U8x16.
    let t0: [u8; 16] = std::array::from_fn(|i| 10 + i as u8);
    let t1: [u8; 16] = std::array::from_fn(|i| 100 + i as u8);
    let idx: [u8; 16] = [0, 15, 16, 31, 32, 255, 5, 20, 1, 17, 14, 30, 33, 0, 16, 200];
    let tbl = run_tern_16(TernOp::TableLookup2U8x16, t0, t1, idx);
    for i in 0..16 {
        let exp = if idx[i] < 16 {
            t0[usize::from(idx[i])]
        } else if idx[i] < 32 {
            t1[usize::from(idx[i] - 16)]
        } else {
            0
        };
        assert_eq!(tbl[i], exp);
    }

    // 2. MulAddI16x8 & MulSubI16x8.
    let a16: [i16; 8] = [10, -20, 300, -400, 1, -1, 0, 123];
    let b16: [i16; 8] = [3, 4, 200, 100, -5, -7, 999, 2];
    let c16: [i16; 8] = [100, 50, 1000, -1000, 0, 10, 42, -200];
    let mut a16_b = [0u8; 16];
    let mut b16_b = [0u8; 16];
    let mut c16_b = [0u8; 16];
    for i in 0..8 {
        a16_b[2 * i..2 * i + 2].copy_from_slice(&a16[i].to_le_bytes());
        b16_b[2 * i..2 * i + 2].copy_from_slice(&b16[i].to_le_bytes());
        c16_b[2 * i..2 * i + 2].copy_from_slice(&c16[i].to_le_bytes());
    }
    let madd16 = run_tern_16(TernOp::MulAddI16x8, a16_b, b16_b, c16_b);
    let msub16 = run_tern_16(TernOp::MulSubI16x8, a16_b, b16_b, c16_b);
    for i in 0..8 {
        assert_eq!(
            i16::from_le_bytes([madd16[2 * i], madd16[2 * i + 1]]),
            c16[i].wrapping_add(a16[i].wrapping_mul(b16[i]))
        );
        assert_eq!(
            i16::from_le_bytes([msub16[2 * i], msub16[2 * i + 1]]),
            c16[i].wrapping_sub(a16[i].wrapping_mul(b16[i]))
        );
    }

    // 3. WidenMulAddU8x8ToU16x8, UdotAddU8x16ToU32x4, SdotAddI8x16ToI32x4, UsdotAddU8I8x16ToI32x4.
    let wma = run_tern_16(TernOp::WidenMulAddU8x8ToU16x8, t0, t1, c16_b);
    for i in 0..8 {
        let acc = u16::from_le_bytes([c16_b[2 * i], c16_b[2 * i + 1]]);
        assert_eq!(
            u16::from_le_bytes([wma[2 * i], wma[2 * i + 1]]),
            acc.wrapping_add(u16::from(t0[i]) * u16::from(t1[i]))
        );
    }
    let udot = run_tern_16(TernOp::UdotAddU8x16ToU32x4, t0, t1, c16_b);
    let sdot = run_tern_16(TernOp::SdotAddI8x16ToI32x4, t0, idx, c16_b);
    let usdot = run_tern_16(TernOp::UsdotAddU8I8x16ToI32x4, t0, idx, c16_b);
    for g in 0..4 {
        let acc_u = u32::from_le_bytes(c16_b[4 * g..4 * g + 4].try_into().unwrap());
        let acc_i = acc_u as i32;
        let exp_u = (0..4).fold(acc_u, |s, k| {
            s.wrapping_add(u32::from(t0[4 * g + k]) * u32::from(t1[4 * g + k]))
        });
        let exp_s = (0..4).fold(acc_i, |s, k| {
            s.wrapping_add(i32::from(t0[4 * g + k] as i8) * i32::from(idx[4 * g + k] as i8))
        });
        let exp_us = (0..4).fold(acc_i, |s, k| {
            s.wrapping_add(i32::from(t0[4 * g + k]) * i32::from(idx[4 * g + k] as i8))
        });
        assert_eq!(
            u32::from_le_bytes(udot[4 * g..4 * g + 4].try_into().unwrap()),
            exp_u
        );
        assert_eq!(
            i32::from_le_bytes(sdot[4 * g..4 * g + 4].try_into().unwrap()),
            exp_s
        );
        assert_eq!(
            i32::from_le_bytes(usdot[4 * g..4 * g + 4].try_into().unwrap()),
            exp_us
        );
    }
}

#[test]
fn packed_float_binary_and_ternary_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as BinOp, PackedFloatTernaryOperation as TernOp,
    };
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };

    let run_bin = |op: BinOp, a: &[u8], b: &[u8], out_len: usize| -> Vec<u8> {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 8), (p(3), 16)]);
        for (idx, chunk) in a.chunks(8).enumerate() {
            let mut bytes = [0u8; 8];
            bytes[..chunk.len()].copy_from_slice(chunk);
            sel.local_address(p(1)).unwrap();
            sel.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, (idx * 8) as u64),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                Instruction::Imm(RIGHT_SCRATCH, u64::from_le_bytes(bytes)),
                Instruction::Store(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        for (idx, chunk) in b.chunks(8).enumerate() {
            let mut bytes = [0u8; 8];
            bytes[..chunk.len()].copy_from_slice(chunk);
            sel.local_address(p(2)).unwrap();
            sel.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, (idx * 8) as u64),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                Instruction::Imm(RIGHT_SCRATCH, u64::from_le_bytes(bytes)),
                Instruction::Store(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        sel.packed_float_binary(p(3), op, &arg(p(1)), &arg(p(2)))
            .unwrap();
        let word_count = out_len / 8;
        let mut out = vec![0u8; out_len];
        for w in 0..word_count {
            let mut code = sel.code.clone();
            code.extend([
                Instruction::LocalAddress(16 + w),
                Instruction::Load(Value(v(90)), SCRATCH),
            ]);
            let val = eval_selected_with_locals(&code, &[], v(90), 24).unwrap();
            out[w * 8..(w + 1) * 8].copy_from_slice(&val.to_le_bytes());
        }
        out
    };

    let run_tern = |op: TernOp, a: &[u8], b: &[u8], c: &[u8], out_len: usize| -> Vec<u8> {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 8), (p(3), 16), (p(4), 24)]);
        for (place, data) in [(p(1), a), (p(2), b), (p(3), c)] {
            for (idx, chunk) in data.chunks(8).enumerate() {
                let mut bytes = [0u8; 8];
                bytes[..chunk.len()].copy_from_slice(chunk);
                sel.local_address(place).unwrap();
                sel.code.extend([
                    Instruction::Imm(RIGHT_SCRATCH, (idx * 8) as u64),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, u64::from_le_bytes(bytes)),
                    Instruction::Store(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
        }
        sel.packed_float_ternary(p(4), op, &arg(p(1)), &arg(p(2)), &arg(p(3)))
            .unwrap();
        let word_count = out_len / 8;
        let mut out = vec![0u8; out_len];
        for w in 0..word_count {
            let mut code = sel.code.clone();
            code.extend([
                Instruction::LocalAddress(24 + w),
                Instruction::Load(Value(v(90)), SCRATCH),
            ]);
            let val = eval_selected_with_locals(&code, &[], v(90), 32).unwrap();
            out[w * 8..(w + 1) * 8].copy_from_slice(&val.to_le_bytes());
        }
        out
    };

    let pack_f32 = |vals: &[f32]| -> Vec<u8> {
        vals.iter()
            .flat_map(|v| v.to_bits().to_le_bytes())
            .collect()
    };
    let unpack_f32 = |bytes: &[u8]| -> Vec<u32> {
        bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&chunk| u32::from_le_bytes(chunk))
            .collect()
    };
    let pack_f64 = |vals: &[f64]| -> Vec<u8> {
        vals.iter()
            .flat_map(|v| v.to_bits().to_le_bytes())
            .collect()
    };
    let unpack_f64 = |bytes: &[u8]| -> Vec<u64> {
        bytes
            .as_chunks::<8>()
            .0
            .iter()
            .map(|&chunk| u64::from_le_bytes(chunk))
            .collect()
    };

    // F32x4 binary ops (including -0.0 / +0.0 / NaN edge cases).
    let a4 = [1.5f32, -2.25, -0.0, f32::NAN];
    let b4 = [0.5f32, -2.25, 0.0, 3.0];
    let a4_b = pack_f32(&a4);
    let b4_b = pack_f32(&b4);
    assert_eq!(
        unpack_f32(&run_bin(BinOp::AddF32x4, &a4_b, &b4_b, 16))[..3],
        [
            (1.5f32 + 0.5).to_bits(),
            (-2.25f32 + -2.25).to_bits(),
            (-0.0f32 + 0.0).to_bits()
        ]
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::SubF32x4, &a4_b, &b4_b, 16))[..3],
        [
            (1.5f32 - 0.5).to_bits(),
            (-2.25f32 - -2.25).to_bits(),
            (-0.0f32 - 0.0).to_bits()
        ]
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::MulF32x4, &a4_b, &b4_b, 16))[..3],
        [
            (1.5f32 * 0.5).to_bits(),
            (-2.25f32 * -2.25).to_bits(),
            (-0.0f32 * 0.0).to_bits()
        ]
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::DivF32x4, &a4_b, &b4_b, 16))[..2],
        [(1.5f32 / 0.5).to_bits(), (-2.25f32 / -2.25).to_bits()]
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::CmpEqF32x4, &a4_b, &b4_b, 16)),
        vec![0, u32::MAX, u32::MAX, 0]
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::CmpLtF32x4, &a4_b, &b4_b, 16)),
        vec![0, 0, 0, 0]
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::CmpLeF32x4, &a4_b, &b4_b, 16)),
        vec![0, u32::MAX, u32::MAX, 0]
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::MinF32x4, &a4_b, &b4_b, 16)),
        vec![
            0.5f32.to_bits(),
            (-2.25f32).to_bits(),
            (-0.0f32).to_bits(),
            3.0f32.to_bits()
        ]
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::MaxF32x4, &a4_b, &b4_b, 16)),
        vec![
            1.5f32.to_bits(),
            (-2.25f32).to_bits(),
            0.0f32.to_bits(),
            3.0f32.to_bits()
        ]
    );

    // ConcatPairF32x4ToF32x8 + F32x8 ops.
    let concat = run_bin(BinOp::ConcatPairF32x4ToF32x8, &a4_b, &b4_b, 32);
    assert_eq!(&concat[..16], &a4_b[..]);
    assert_eq!(&concat[16..], &b4_b[..]);
    let a8 = [1.0f32, 2.0, -3.0, 4.0, 5.0, -6.0, 7.0, 8.0];
    let b8 = [0.5f32, 3.0, -3.0, 1.0, 2.0, -7.0, 7.0, 9.0];
    let a8_b = pack_f32(&a8);
    let b8_b = pack_f32(&b8);
    assert_eq!(
        unpack_f32(&run_bin(BinOp::AddF32x8, &a8_b, &b8_b, 32)),
        a8.iter()
            .zip(b8.iter())
            .map(|(x, y)| (x + y).to_bits())
            .collect::<Vec<_>>()
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::SubF32x8, &a8_b, &b8_b, 32)),
        a8.iter()
            .zip(b8.iter())
            .map(|(x, y)| (x - y).to_bits())
            .collect::<Vec<_>>()
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::MulF32x8, &a8_b, &b8_b, 32)),
        a8.iter()
            .zip(b8.iter())
            .map(|(x, y)| (x * y).to_bits())
            .collect::<Vec<_>>()
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::CmpLtF32x8, &a8_b, &b8_b, 32)),
        a8.iter()
            .zip(b8.iter())
            .map(|(x, y)| if x < y { u32::MAX } else { 0 })
            .collect::<Vec<_>>()
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::MinF32x8, &a8_b, &b8_b, 32)),
        a8.iter()
            .zip(b8.iter())
            .map(|(x, y)| x.min(*y).to_bits())
            .collect::<Vec<_>>()
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::MaxF32x8, &a8_b, &b8_b, 32)),
        a8.iter()
            .zip(b8.iter())
            .map(|(x, y)| x.max(*y).to_bits())
            .collect::<Vec<_>>()
    );

    // F32x16 Add & Mul.
    let a16: Vec<f32> = (0..16).map(|i| (i as f32) * 0.5 - 3.0).collect();
    let b16: Vec<f32> = (0..16).map(|i| (15 - i) as f32 * 0.25 + 1.0).collect();
    let a16_b = pack_f32(&a16);
    let b16_b = pack_f32(&b16);
    assert_eq!(
        unpack_f32(&run_bin(BinOp::AddF32x16, &a16_b, &b16_b, 64)),
        a16.iter()
            .zip(b16.iter())
            .map(|(x, y)| (x + y).to_bits())
            .collect::<Vec<_>>()
    );
    assert_eq!(
        unpack_f32(&run_bin(BinOp::MulF32x16, &a16_b, &b16_b, 64)),
        a16.iter()
            .zip(b16.iter())
            .map(|(x, y)| (x * y).to_bits())
            .collect::<Vec<_>>()
    );

    // F64x2 ops.
    let a2 = [1.25f64, -3.5];
    let b2 = [2.5f64, -3.5];
    let a2_b = pack_f64(&a2);
    let b2_b = pack_f64(&b2);
    assert_eq!(
        unpack_f64(&run_bin(BinOp::AddF64x2, &a2_b, &b2_b, 16)),
        vec![(1.25f64 + 2.5).to_bits(), (-3.5f64 + -3.5).to_bits()]
    );
    assert_eq!(
        unpack_f64(&run_bin(BinOp::DivF64x2, &a2_b, &b2_b, 16)),
        vec![(1.25f64 / 2.5).to_bits(), (-3.5f64 / -3.5).to_bits()]
    );
    assert_eq!(
        unpack_f64(&run_bin(BinOp::CmpLtF64x2, &a2_b, &b2_b, 16)),
        vec![u64::MAX, 0]
    );
    assert_eq!(
        unpack_f64(&run_bin(BinOp::CmpLeF64x2, &a2_b, &b2_b, 16)),
        vec![u64::MAX, u64::MAX]
    );
    assert_eq!(
        unpack_f64(&run_bin(BinOp::MaxF64x2, &a2_b, &b2_b, 16)),
        vec![2.5f64.to_bits(), (-3.5f64).to_bits()]
    );

    // Ternary FMA (F32x4, F32x8, F32x16, F64x2) + BitSelect (F32x4, F32x8).
    let c4 = [0.25f32, 1.0, -2.0, 5.0];
    let fma4_a = [1.5f32, -2.25, 3.0, -4.0];
    let fma4_b = [0.5f32, 4.0, -1.5, 2.5];
    assert_eq!(
        unpack_f32(&run_tern(
            TernOp::FmaF32x4,
            &pack_f32(&fma4_a),
            &pack_f32(&fma4_b),
            &pack_f32(&c4),
            16
        )),
        (0..4)
            .map(|i| fma4_a[i].mul_add(fma4_b[i], c4[i]).to_bits())
            .collect::<Vec<_>>()
    );
    let c8 = [10.0f32; 8];
    assert_eq!(
        unpack_f32(&run_tern(
            TernOp::FmaF32x8,
            &pack_f32(&c8),
            &a8_b,
            &b8_b,
            32
        )),
        (0..8)
            .map(|i| a8[i].mul_add(b8[i], c8[i]).to_bits())
            .collect::<Vec<_>>()
    );
    let c16 = vec![0.125f32; 16];
    assert_eq!(
        unpack_f32(&run_tern(
            TernOp::FmaF32x16,
            &pack_f32(&c16),
            &a16_b,
            &b16_b,
            64
        )),
        (0..16)
            .map(|i| a16[i].mul_add(b16[i], c16[i]).to_bits())
            .collect::<Vec<_>>()
    );
    let c2 = [0.75f64, -1.25];
    assert_eq!(
        unpack_f64(&run_tern(
            TernOp::FmaF64x2,
            &a2_b,
            &b2_b,
            &pack_f64(&c2),
            16
        )),
        (0..2)
            .map(|i| a2[i].mul_add(b2[i], c2[i]).to_bits())
            .collect::<Vec<_>>()
    );
    let mask4: Vec<u8> = [u32::MAX, 0, 0xFFFF_0000u32, 0x0000_FFFFu32]
        .iter()
        .flat_map(|m| m.to_le_bytes())
        .collect();
    let sel4 = run_tern(TernOp::BitSelectF32x4, &mask4, &a4_b, &b4_b, 16);
    for idx in 0..16 {
        assert_eq!(
            sel4[idx],
            (a4_b[idx] & mask4[idx]) | (b4_b[idx] & !mask4[idx])
        );
    }
    let mask8: Vec<u8> = [
        u32::MAX,
        0,
        u32::MAX,
        0,
        0,
        u32::MAX,
        0xF0F0_F0F0,
        0x0F0F_0F0F,
    ]
    .iter()
    .flat_map(|m| m.to_le_bytes())
    .collect();
    let sel8 = run_tern(TernOp::BitSelectF32x8, &mask8, &a8_b, &b8_b, 32);
    for idx in 0..32 {
        assert_eq!(
            sel8[idx],
            (a8_b[idx] & mask8[idx]) | (b8_b[idx] & !mask8[idx])
        );
    }
}

#[test]
fn packed_float_unary_all_30_ops_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::PackedFloatUnaryOperation as UnOp;
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let p = |n: u64| PlaceId::new(n).unwrap();
    let v = |n: u64| ValueId::new(n).unwrap();
    let arg = |place: PlaceId| StructuralArgument {
        place,
        access: StructuralAccess::SharedBorrow,
        path: vec![],
    };

    let run_un = |op: UnOp, src: &[u8], out_len: usize| -> Vec<u8> {
        let mut sel = selector();
        sel.set_locals(vec![(p(1), 0), (p(2), 8)]);
        for (idx, chunk) in src.chunks(8).enumerate() {
            let mut bytes = [0u8; 8];
            bytes[..chunk.len()].copy_from_slice(chunk);
            sel.local_address(p(1)).unwrap();
            sel.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, (idx * 8) as u64),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                Instruction::Imm(RIGHT_SCRATCH, u64::from_le_bytes(bytes)),
                Instruction::Store(SCRATCH, RIGHT_SCRATCH),
            ]);
        }
        sel.packed_float_unary(p(2), op, &arg(p(1))).unwrap();
        let word_count = out_len.div_ceil(8);
        let mut out = vec![0u8; word_count * 8];
        for w in 0..word_count {
            let mut code = sel.code.clone();
            code.extend([
                Instruction::LocalAddress(8 + w),
                Instruction::Load(Value(v(90)), SCRATCH),
            ]);
            let val = eval_selected_with_locals(&code, &[], v(90), 16).unwrap();
            out[w * 8..(w + 1) * 8].copy_from_slice(&val.to_le_bytes());
        }
        out.truncate(out_len);
        out
    };

    let pack_f32 = |vals: &[f32]| -> Vec<u8> {
        vals.iter()
            .flat_map(|x| x.to_bits().to_le_bytes())
            .collect()
    };
    let unpack_u32 = |bytes: &[u8]| -> Vec<u32> {
        bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|&chunk| u32::from_le_bytes(chunk))
            .collect()
    };
    let pack_f64 = |vals: &[f64]| -> Vec<u8> {
        vals.iter()
            .flat_map(|x| x.to_bits().to_le_bytes())
            .collect()
    };
    let unpack_u64 = |bytes: &[u8]| -> Vec<u64> {
        bytes
            .as_chunks::<8>()
            .0
            .iter()
            .map(|&chunk| u64::from_le_bytes(chunk))
            .collect()
    };

    // 1. Copy / Half / Load / Store / Splat / Shuffle / Neg / Abs.
    let a4 = [1.5f32, -2.25, -0.0, 9.0];
    let a4_b = pack_f32(&a4);
    assert_eq!(run_un(UnOp::LoadLeF32x4, &a4_b, 16), a4_b);
    assert_eq!(run_un(UnOp::StoreLeF32x4, &a4_b, 16), a4_b);
    let a2 = [4.0f64, -9.0];
    let a2_b = pack_f64(&a2);
    assert_eq!(run_un(UnOp::LoadLeF64x2, &a2_b, 16), a2_b);
    assert_eq!(run_un(UnOp::StoreLeF64x2, &a2_b, 16), a2_b);

    let a8 = [1.0f32, -2.0, 3.0, -4.0, 5.0, -6.0, 7.0, -8.0];
    let a8_b = pack_f32(&a8);
    assert_eq!(run_un(UnOp::LowHalfF32x8, &a8_b, 16), a8_b[..16]);
    assert_eq!(run_un(UnOp::HighHalfF32x8, &a8_b, 16), a8_b[16..]);
    assert_eq!(
        unpack_u32(&run_un(UnOp::SplatF32x8, &pack_f32(&[-3.75]), 32)),
        vec![(-3.75f32).to_bits(); 8]
    );
    assert_eq!(
        unpack_u32(&run_un(
            UnOp::ShuffleF32x4 {
                control: 0b00_11_01_10
            },
            &a4_b,
            16
        )),
        vec![
            a4[2].to_bits(),
            a4[1].to_bits(),
            a4[3].to_bits(),
            a4[0].to_bits()
        ]
    );
    assert_eq!(
        unpack_u32(&run_un(UnOp::NegF32x4, &a4_b, 16)),
        a4.iter()
            .map(|x| x.to_bits() ^ 0x8000_0000)
            .collect::<Vec<_>>()
    );
    assert_eq!(
        unpack_u32(&run_un(UnOp::NegF32x8, &a8_b, 32)),
        a8.iter()
            .map(|x| x.to_bits() ^ 0x8000_0000)
            .collect::<Vec<_>>()
    );
    assert_eq!(
        unpack_u32(&run_un(UnOp::AbsF32x4, &a4_b, 16)),
        a4.iter()
            .map(|x| x.to_bits() & 0x7fff_ffff)
            .collect::<Vec<_>>()
    );
    assert_eq!(
        unpack_u64(&run_un(UnOp::NegF64x2, &a2_b, 16)),
        a2.iter()
            .map(|x| x.to_bits() ^ 0x8000_0000_0000_0000)
            .collect::<Vec<_>>()
    );
    assert_eq!(
        unpack_u64(&run_un(UnOp::AbsF64x2, &a2_b, 16)),
        a2.iter()
            .map(|x| x.to_bits() & 0x7fff_ffff_ffff_ffff)
            .collect::<Vec<_>>()
    );

    // 2. Sqrt.
    assert_eq!(
        unpack_u32(&run_un(
            UnOp::SqrtF32x4,
            &pack_f32(&[0.0, 2.25, 9.0, 16.0]),
            16
        )),
        vec![
            0.0f32.to_bits(),
            1.5f32.to_bits(),
            3.0f32.to_bits(),
            4.0f32.to_bits()
        ]
    );
    assert_eq!(
        unpack_u64(&run_un(UnOp::SqrtF64x2, &pack_f64(&[4.0, 2.25]), 16)),
        vec![2.0f64.to_bits(), 1.5f64.to_bits()]
    );

    // 3. Horizontal reductions (Hsum, Hmin, Hmax).
    assert_eq!(
        unpack_u32(&run_un(UnOp::HsumF32x4, &a4_b, 4)),
        vec![((a4[0] + a4[1]) + (a4[2] + a4[3])).to_bits()]
    );
    assert_eq!(
        unpack_u32(&run_un(UnOp::HminF32x4, &a4_b, 4)),
        vec![(-2.25f32).to_bits()]
    );
    assert_eq!(
        unpack_u32(&run_un(UnOp::HmaxF32x4, &a4_b, 4)),
        vec![9.0f32.to_bits()]
    );
    let hsum8_expected = ((a8[0] + a8[4]) + (a8[1] + a8[5])) + ((a8[2] + a8[6]) + (a8[3] + a8[7]));
    assert_eq!(
        unpack_u32(&run_un(UnOp::HsumF32x8, &a8_b, 4)),
        vec![hsum8_expected.to_bits()]
    );
    assert_eq!(
        unpack_u64(&run_un(UnOp::HsumF64x2, &a2_b, 8)),
        vec![(a2[0] + a2[1]).to_bits()]
    );
    assert_eq!(
        unpack_u64(&run_un(UnOp::HminF64x2, &a2_b, 8)),
        vec![(-9.0f64).to_bits()]
    );
    assert_eq!(
        unpack_u64(&run_un(UnOp::HmaxF64x2, &a2_b, 8)),
        vec![4.0f64.to_bits()]
    );

    // 4. i32 <-> f32 conversions (including saturating NaN/overflow/underflow).
    let i4 = [0i32, -42, 123456, i32::MIN];
    let i4_b: Vec<u8> = i4.iter().flat_map(|x| x.to_le_bytes()).collect();
    assert_eq!(
        unpack_u32(&run_un(UnOp::ConvertI32x4ToF32x4, &i4_b, 16)),
        i4.iter().map(|&x| (x as f32).to_bits()).collect::<Vec<_>>()
    );
    let i8 = [-100i32, -1, 0, 1, 7, 1024, 999_999, i32::MAX];
    let i8_b: Vec<u8> = i8.iter().flat_map(|x| x.to_le_bytes()).collect();
    assert_eq!(
        unpack_u32(&run_un(UnOp::ConvertI32x8ToF32x8, &i8_b, 32)),
        i8.iter().map(|&x| (x as f32).to_bits()).collect::<Vec<_>>()
    );
    let sat4 = [3.9f32, -4.9, 1e30, f32::NAN];
    assert_eq!(
        unpack_u32(&run_un(
            UnOp::ConvertF32x4ToI32x4Saturating,
            &pack_f32(&sat4),
            16
        )),
        vec![3u32, (-4i32) as u32, i32::MAX as u32, 0u32]
    );
    let sat8 = [
        -1e30f32,
        -2_147_483_648.0,
        -0.9,
        0.0,
        42.75,
        2_147_483_648.0,
        f32::INFINITY,
        f32::NEG_INFINITY,
    ];
    assert_eq!(
        unpack_u32(&run_un(
            UnOp::ConvertF32x8ToI32x8Saturating,
            &pack_f32(&sat8),
            32
        )),
        vec![
            i32::MIN as u32,
            i32::MIN as u32,
            0u32,
            0u32,
            42u32,
            i32::MAX as u32,
            i32::MAX as u32,
            i32::MIN as u32,
        ]
    );

    // 5. f16 <-> f32 conversions (zero, subnormal, normal, inf, NaN, nearest-even rounding).
    let h4: [u16; 4] = [0x0000, 0x0001, 0x3c00, 0xfc00]; // +0, min subnormal, 1.0, -inf
    let h4_b: Vec<u8> = h4.iter().flat_map(|x| x.to_le_bytes()).collect();
    assert_eq!(
        unpack_u32(&run_un(UnOp::ConvertF16x4ToF32x4, &h4_b, 16)),
        vec![0x0000_0000, 0x3380_0000, 0x3f80_0000, 0xff80_0000]
    );
    let h8: [u16; 8] = [
        0x8000, 0x03ff, 0x0400, 0x7bff, 0x7c00, 0x7c01, 0xbc00, 0x4000,
    ];
    let h8_b: Vec<u8> = h8.iter().flat_map(|x| x.to_le_bytes()).collect();
    let f8_from_h = run_un(UnOp::ConvertF16x8ToF32x8, &h8_b, 32);
    let roundtrip_h8 = run_un(UnOp::ConvertF32x8ToF16x8, &f8_from_h, 16);
    let roundtrip_u16: Vec<u16> = roundtrip_h8
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&chunk| u16::from_le_bytes(chunk))
        .collect();
    assert_eq!(
        roundtrip_u16,
        vec![
            0x8000, 0x03ff, 0x0400, 0x7bff, 0x7c00, 0x7e01, 0xbc00, 0x4000
        ]
    );
    // Exact nearest-even boundary cases for single_to_half.
    let boundary_f32: [u32; 4] = [0x3300_0000, 0x3300_0001, 0x3f80_1000, 0x3f80_3000];
    let boundary_b: Vec<u8> = boundary_f32.iter().flat_map(|x| x.to_le_bytes()).collect();
    let boundary_h4 = run_un(UnOp::ConvertF32x4ToF16x4, &boundary_b, 8);
    let boundary_u16: Vec<u16> = boundary_h4
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&chunk| u16::from_le_bytes(chunk))
        .collect();
    assert_eq!(boundary_u16, vec![0x0000, 0x0001, 0x3c00, 0x3c02]);
}
