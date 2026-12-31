use super::*;
use crate::isa_alpha::{bind, encoding::Tape};
use allocation::ScalarHome;
use calling_conventions::{IndirectPointerLocation, ValueLocation};
use register_environment::validated_alpha_physical_register_model;
use semantic_vocabulary::IntegerSign;

fn value_id(id: u64) -> ValueId {
    ValueId::new(id).unwrap()
}

fn place_id(id: u64) -> PlaceId {
    PlaceId::new(id).unwrap()
}

fn type_id(id: u64) -> StructuralTypeId {
    StructuralTypeId::new(id).unwrap()
}

fn machine_id(id: u64) -> MachineId {
    MachineId::new(id).unwrap()
}

fn field_id(id: u64) -> semantic_vocabulary::StructuralFieldId {
    semantic_vocabulary::StructuralFieldId::new(id).unwrap()
}

fn case_id(id: u64) -> semantic_vocabulary::StructuralCaseId {
    semantic_vocabulary::StructuralCaseId::new(id).unwrap()
}

fn block_id(id: u64) -> semantic_vocabulary::BlockId {
    semantic_vocabulary::BlockId::new(id).unwrap()
}

fn obligation_id(id: u64) -> semantic_vocabulary::ObligationId {
    semantic_vocabulary::ObligationId::new(id).unwrap()
}

fn signed_integer(bits: u16) -> IntegerType {
    IntegerType::new(IntegerSign::Signed, bits).unwrap()
}

fn unsigned_integer(bits: u16) -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, bits).unwrap()
}

fn signed_scalar(bits: u16) -> semantic_vocabulary::ScalarType {
    semantic_vocabulary::ScalarType::Integer(signed_integer(bits))
}

fn unsigned_scalar(bits: u16) -> semantic_vocabulary::ScalarType {
    semantic_vocabulary::ScalarType::Integer(unsigned_integer(bits))
}

fn closed_signed(bits: u16) -> ClosedScalarType {
    ClosedScalarType::try_from(signed_scalar(bits)).unwrap()
}

fn closed_unsigned(bits: u16) -> ClosedScalarType {
    ClosedScalarType::try_from(unsigned_scalar(bits)).unwrap()
}

fn closed_float(format: semantic_vocabulary::IeeeFloatFormat) -> ClosedScalarType {
    ClosedScalarType::IeeeFloat(format)
}

fn structural_type(
    id: StructuralTypeId,
    identity: u32,
    shape: terminal_psi::StructuralTypeShape,
) -> terminal_psi::StructuralTypeDeclaration {
    use terminal_psi::{StructuralMultiplicity, StructuralTypeDeclaration, TerminalIdentityIndex};
    StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex(identity),
        quotient_carrier: None,
        id,
        identity: TerminalIdentityIndex(identity),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: vec![],
    }
}

fn primitive_scalar_type(
    id: StructuralTypeId,
    scalar: semantic_vocabulary::ScalarType,
) -> terminal_psi::StructuralTypeDeclaration {
    structural_type(
        id,
        id.get() as u32,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar),
    )
}

fn reference_type(
    id: StructuralTypeId,
    referent: StructuralTypeId,
    access: terminal_psi::StructuralAccess,
) -> terminal_psi::StructuralTypeDeclaration {
    structural_type(
        id,
        id.get() as u32,
        terminal_psi::StructuralTypeShape::Reference { referent, access },
    )
}

fn element_view_type(
    id: StructuralTypeId,
    element: StructuralTypeId,
    access: terminal_psi::StructuralAccess,
) -> terminal_psi::StructuralTypeDeclaration {
    structural_type(
        id,
        id.get() as u32,
        terminal_psi::StructuralTypeShape::ElementView {
            element,
            access: Some(access),
        },
    )
}

fn fixed_array_type(
    id: StructuralTypeId,
    element: StructuralTypeId,
    length: u64,
) -> terminal_psi::StructuralTypeDeclaration {
    structural_type(
        id,
        id.get() as u32,
        terminal_psi::StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        },
    )
}

fn packed_record_type(
    id: StructuralTypeId,
    fields: Vec<terminal_psi::StructuralFieldDeclaration>,
) -> terminal_psi::StructuralTypeDeclaration {
    structural_type(
        id,
        id.get() as u32,
        terminal_psi::StructuralTypeShape::Record {
            fields,
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
    )
}

fn no_cleanup(
    mut declaration: terminal_psi::StructuralTypeDeclaration,
) -> terminal_psi::StructuralTypeDeclaration {
    declaration.no_code_affine_cleanup = true;
    declaration
}

fn relevant_field(
    id: semantic_vocabulary::StructuralFieldId,
    identity: u32,
    field_type: terminal_psi::StructuralFieldType,
) -> terminal_psi::StructuralFieldDeclaration {
    use terminal_psi::{BindingRelevance, StructuralFieldDeclaration, TerminalIdentityIndex};
    StructuralFieldDeclaration {
        declaration_identity: TerminalIdentityIndex(identity),
        inline_carrier: None,
        id,
        identity: TerminalIdentityIndex(identity),
        relevance: BindingRelevance::Relevant,
        field_type,
        storage: None,
    }
}

fn case_decl(
    id: u64,
    identity: u32,
    fields: Vec<terminal_psi::StructuralFieldDeclaration>,
) -> terminal_psi::StructuralCaseDeclaration {
    use terminal_psi::{StructuralCaseDeclaration, TerminalIdentityIndex};
    StructuralCaseDeclaration {
        declaration_identity: TerminalIdentityIndex(identity),
        id: case_id(id),
        identity: TerminalIdentityIndex(identity),
        fields,
    }
}

fn scalar_initializer(
    field: semantic_vocabulary::StructuralFieldId,
    value: ValueId,
) -> RecordFieldInitializer {
    RecordFieldInitializer {
        field,
        value: RecordFieldValue::Scalar {
            value,
            range_obligation: None,
        },
    }
}

fn structural_argument(
    place: PlaceId,
    access: terminal_psi::StructuralAccess,
) -> terminal_psi::StructuralArgument {
    terminal_psi::StructuralArgument {
        place,
        access,
        path: vec![].into(),
    }
}

fn owned_structural_arg(place: PlaceId) -> terminal_psi::StructuralArgument {
    structural_argument(place, terminal_psi::StructuralAccess::Owned)
}

fn shared_structural_arg(place: PlaceId) -> terminal_psi::StructuralArgument {
    structural_argument(place, terminal_psi::StructuralAccess::SharedBorrow)
}

fn mutable_structural_arg(place: PlaceId) -> terminal_psi::StructuralArgument {
    structural_argument(place, terminal_psi::StructuralAccess::MutableBorrow)
}

fn whole_byte_operand(place: PlaceId, length: ValueId) -> ByteSequenceOperand {
    ByteSequenceOperand::Whole {
        source: shared_structural_arg(place),
        length,
    }
}

fn empty_alpha_call(callee: MachineId) -> legalized_operations::LegalizedScalarCall {
    let call_plan = calling_conventions::evaluate_call_plan(
        CallingPolicy::Alpha,
        &calling_conventions::CallSignature {
            parameters: vec![],
            result: None,
        },
    )
    .unwrap();
    legalized_operations::LegalizedScalarCall {
        suspension_crossing: None,
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
        source: target_vocabulary::NativeCallOrigin::Authored,
        target: AbstractCallTarget::Machine(callee),
        call_plan,
        arguments: std::sync::Arc::from([]),
        result_placement: None,
        structural_result: None,
        claim_transfers: std::sync::Arc::from([]),
        requirement_obligations: std::sync::Arc::from([]),
        crash_continuations: std::sync::Arc::from([]),
    }
}

fn runtime_index_operand(
    value: ValueId,
    stride: u32,
    extent: u64,
    obligation: semantic_vocabulary::ObligationId,
) -> LegalizedRuntimeIndexOperand {
    LegalizedRuntimeIndexOperand {
        operand: abstract_operations::values::AbstractResult {
            value,
            scalar_type: unsigned_scalar(64),
        },
        stride,
        extent: Some(extent),
        obligation,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
    }
}

fn case_branch<'a>(
    target: semantic_vocabulary::BlockId,
    case_tag: u64,
    payloads: Vec<CasePayloadLoad>,
) -> CaseBranch<'a> {
    CaseBranch {
        target,
        case_tag,
        payloads,
        structural_bindings: &[],
        cleanup_calls: &[],
    }
}

fn write_local_words(selector_instance: &mut Selector<'_>, place: PlaceId, words: &[u64]) {
    for (word_index, &word) in words.iter().enumerate() {
        selector_instance.local_address(place).unwrap();
        selector_instance.code.extend([
            Instruction::Imm(RIGHT_SCRATCH, (word_index * 8) as u64),
            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, word),
            Instruction::Store(SCRATCH, RIGHT_SCRATCH),
        ]);
    }
}

fn read_local_words(
    code: &[Instruction],
    base_slot: usize,
    word_count: usize,
    local_words: usize,
) -> Vec<u64> {
    let probe = value_id(900);
    (0..word_count)
        .map(|word_index| {
            let mut probe_code = code.to_vec();
            probe_code.extend([
                Instruction::LocalAddress(base_slot + word_index),
                Instruction::Load(Value(probe), SCRATCH),
            ]);
            eval_selected_with_locals(&probe_code, &[], probe, local_words).unwrap()
        })
        .collect()
}

fn eval_wide_slot(
    code: &[Instruction],
    inputs: &[(ValueId, u64)],
    slot: usize,
    local_words: usize,
) -> u128 {
    let low_output = value_id(900);
    let high_output = value_id(901);
    let mut low_code = code.to_vec();
    low_code.extend([
        Instruction::LocalAddress(slot),
        Instruction::Load(Value(low_output), SCRATCH),
    ]);
    let mut high_code = code.to_vec();
    high_code.extend([
        Instruction::LocalAddress(slot + 1),
        Instruction::Load(Value(high_output), SCRATCH),
    ]);
    let low = eval_selected_with_locals(&low_code, inputs, low_output, local_words).unwrap();
    let high = eval_selected_with_locals(&high_code, inputs, high_output, local_words).unwrap();
    u128::from(low) | (u128::from(high) << 64)
}

#[track_caller]
fn assert_eval_raw_outputs(
    code: &[Instruction],
    raw_inputs: &[(u64, u64)],
    local_words: usize,
    raw_expected: &[(u64, u64)],
) {
    let inputs: Vec<(ValueId, u64)> = raw_inputs
        .iter()
        .map(|&(id, value)| (value_id(id), value))
        .collect();
    for &(output_raw_id, expected_value) in raw_expected {
        let output_id = value_id(output_raw_id);
        assert_eq!(
            eval_selected_with_locals(code, &inputs, output_id, local_words).unwrap(),
            expected_value,
            "unexpected output for value {:?}",
            output_id
        );
    }
}

fn write_packed_bytes(selector_instance: &mut Selector<'_>, place: PlaceId, data: &[u8]) {
    let words: Vec<u64> = data
        .chunks(8)
        .map(|chunk| {
            let mut bytes = [0u8; 8];
            bytes[..chunk.len()].copy_from_slice(chunk);
            u64::from_le_bytes(bytes)
        })
        .collect();
    write_local_words(selector_instance, place, &words);
}

fn read_packed_bytes(
    selector_instance: &Selector<'_>,
    base_slot: usize,
    output_length: usize,
    frame_words: usize,
) -> Vec<u8> {
    let word_count = output_length.div_ceil(8);
    let words = read_local_words(&selector_instance.code, base_slot, word_count, frame_words);
    let mut output_bytes = Vec::with_capacity(word_count * 8);
    for word in words {
        output_bytes.extend_from_slice(&word.to_le_bytes());
    }
    output_bytes.truncate(output_length);
    output_bytes
}

fn selector<'a>() -> Selector<'a> {
    Selector {
        machine: machine_id(1),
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

fn selector_with_resolver(rows: &[terminal_psi::StructuralTypeDeclaration]) -> Selector<'_> {
    Selector {
        resolver: Some(StructuralLayoutResolver::new(rows).unwrap()),
        ..selector()
    }
}

impl Selector<'_> {
    fn place_meta_mut(&mut self, place: PlaceId) -> &mut PlaceMeta {
        let index = match self
            .places
            .binary_search_by_key(&place, |entry| entry.place)
        {
            Ok(found) => found,
            Err(_) => {
                self.places.push(PlaceMeta {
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
                });
                self.places.sort_unstable_by_key(|entry| entry.place);
                self.places
                    .binary_search_by_key(&place, |entry| entry.place)
                    .unwrap()
            }
        };
        &mut self.places[index]
    }

    fn value_meta_mut(&mut self, id: ValueId) -> &mut ValueMeta {
        let index = match self.values.binary_search_by_key(&id, |entry| entry.id) {
            Ok(found) => found,
            Err(_) => {
                self.values.push(ValueMeta {
                    id,
                    scalar_type: None,
                    wide_slot: None,
                });
                self.values.sort_unstable_by_key(|entry| entry.id);
                self.values
                    .binary_search_by_key(&id, |entry| entry.id)
                    .unwrap()
            }
        };
        &mut self.values[index]
    }

    fn set_place_field<T>(
        &mut self,
        rows: impl IntoIterator<Item = (PlaceId, T)>,
        accessor: fn(&mut PlaceMeta) -> &mut Option<T>,
    ) {
        for entry in &mut self.places {
            *accessor(entry) = None;
        }
        for (place, value) in rows {
            *accessor(self.place_meta_mut(place)) = Some(value);
        }
    }

    fn set_place_flag(
        &mut self,
        places: impl IntoIterator<Item = PlaceId>,
        accessor: fn(&mut PlaceMeta) -> &mut bool,
    ) {
        for entry in &mut self.places {
            *accessor(entry) = false;
        }
        for place in places {
            *accessor(self.place_meta_mut(place)) = true;
        }
    }

    fn set_value_field<T>(
        &mut self,
        rows: impl IntoIterator<Item = (ValueId, T)>,
        accessor: fn(&mut ValueMeta) -> &mut Option<T>,
    ) {
        for entry in &mut self.values {
            *accessor(entry) = None;
        }
        for (id, value) in rows {
            *accessor(self.value_meta_mut(id)) = Some(value);
        }
    }

    fn set_locals(&mut self, rows: impl IntoIterator<Item = (PlaceId, usize)>) {
        self.set_place_field(rows, |entry| &mut entry.slot);
    }

    fn set_local_slots(&mut self, rows: &[(u64, usize)]) {
        self.set_locals(rows.iter().map(|&(id, slot)| (place_id(id), slot)));
    }

    fn set_param_pointers(&mut self, places: impl IntoIterator<Item = PlaceId>) {
        self.set_place_flag(places, |entry| &mut entry.param_pointer);
    }

    fn set_readonly_param_places(&mut self, places: impl IntoIterator<Item = PlaceId>) {
        self.set_place_flag(places, |entry| &mut entry.readonly_param);
    }

    fn set_scalar_ref_descriptors(&mut self, places: impl IntoIterator<Item = PlaceId>) {
        self.set_place_flag(places, |entry| &mut entry.scalar_ref_descriptor);
    }

    fn set_primitive_locals(
        &mut self,
        rows: impl IntoIterator<Item = (PlaceId, ClosedScalarType)>,
    ) {
        self.set_place_field(rows, |entry| &mut entry.primitive_scalar);
    }

    fn set_block_structural_params(
        &mut self,
        rows: impl IntoIterator<Item = (PlaceId, BlockParamKind)>,
    ) {
        self.set_place_field(rows, |entry| &mut entry.block_param);
    }

    fn set_place_type_ids(&mut self, rows: &[(u64, StructuralTypeId)]) {
        self.set_place_field(
            rows.iter()
                .map(|&(id, structural_type)| (place_id(id), structural_type)),
            |entry| &mut entry.structural_type,
        );
    }

    fn set_array_locals(&mut self, rows: impl IntoIterator<Item = (PlaceId, ScalarArrayStorage)>) {
        self.set_place_field(rows, |entry| &mut entry.array_local);
    }

    fn set_structural_arrays(
        &mut self,
        rows: impl IntoIterator<Item = (PlaceId, StructuralArrayLayout)>,
    ) {
        self.set_place_field(rows, |entry| &mut entry.structural_array);
    }

    fn set_element_views(&mut self, rows: impl IntoIterator<Item = (PlaceId, LocalElementView)>) {
        self.set_place_field(rows, |entry| &mut entry.element_view);
    }

    fn set_byte_locals(&mut self, rows: impl IntoIterator<Item = (PlaceId, LocalByteSequence)>) {
        self.set_place_field(rows, |entry| &mut entry.byte_local);
    }

    fn set_value_types(&mut self, rows: impl IntoIterator<Item = (ValueId, ClosedScalarType)>) {
        self.set_value_field(rows, |entry| &mut entry.scalar_type);
    }

    fn set_value_type_ids(&mut self, rows: &[(u64, ClosedScalarType)]) {
        self.set_value_types(
            rows.iter()
                .map(|&(id, scalar_type)| (value_id(id), scalar_type)),
        );
    }

    fn set_wide_values(&mut self, rows: impl IntoIterator<Item = (ValueId, usize)>) {
        self.set_value_field(rows, |entry| &mut entry.wide_slot);
    }
}

fn eval_selected(
    code: &[Instruction],
    inputs: &[(ValueId, u64)],
    output_value_id: ValueId,
) -> Result<u64, ()> {
    eval_selected_with_locals(code, inputs, output_value_id, 0)
}

fn eval_selected_with_locals(
    code: &[Instruction],
    inputs: &[(ValueId, u64)],
    output_value_id: ValueId,
    local_words: usize,
) -> Result<u64, ()> {
    eval_selected_with_locals_and_output(code, inputs, output_value_id, local_words)
        .map(|(value, _)| value)
}

fn eval_selected_with_locals_and_output(
    code: &[Instruction],
    inputs: &[(ValueId, u64)],
    output_value_id: ValueId,
    local_words: usize,
) -> Result<(u64, Vec<u8>), ()> {
    let model = validated_alpha_physical_register_model().model();
    let frame = allocation::plan_scalar_frame(local_words, 0, &[]).unwrap();
    let mut homes: Vec<(ValueId, ScalarHome)> = inputs
        .iter()
        .enumerate()
        .map(|(index, &(id, _))| (id, ScalarHome::Register(model.views[16 + index].id)))
        .collect();
    if !homes.iter().any(|(id, _)| *id == output_value_id) {
        let register_index = 16 + homes.len();
        homes.push((
            output_value_id,
            ScalarHome::Register(model.views[register_index].id),
        ));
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
    full.push(Instruction::Mov(RESULT, Value(output_value_id)));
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
    let first = Label::Function(machine_id(1));
    let second = Label::Function(machine_id(2));
    let saved = Fixed(16);
    let slot = place_id(1);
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
        let mut callee_selector = selector();
        callee_selector.set_locals([(slot, 0)]);
        callee_selector.set_byte_locals([(slot, LocalByteSequence::ViewSlot { writable: false })]);
        callee_selector
            .code
            .extend([Instruction::Label(label), Instruction::EnterFrame]);
        callee_selector
            .establish_byte_sequence_literal(slot, bytes)
            .unwrap();
        callee_selector
            .byte_sequence_backing_ptr(slot, RESULT)
            .unwrap();
        callee_selector
            .code
            .extend([Instruction::LeaveFrame, Instruction::Return]);
        code.extend(callee_selector.code);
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
    let read_u64 = |slice: &[u8], offset: usize| {
        u64::from_le_bytes(slice[offset..offset + 8].try_into().unwrap())
    };
    let mut memory = vec![0u8; TEST_FRAME + 4096];
    memory[..bytes.len()].copy_from_slice(bytes);
    let mut registers = [0u64; 256];
    let mut return_stack = Vec::new();
    let mut stdout = Vec::new();
    registers[1] = TEST_FRAME as u64;
    registers[2] = WORD_BYTES; // STRIDE constant register
    let mut program_counter = 0usize;
    let mut steps = 0usize;
    while program_counter < bytes.len() {
        steps += 1;
        assert!(steps < 100_000, "Alpha test tape exceeded step limit");
        match bytes[program_counter] {
            0x00 => return Ok((registers[usize::from(bytes[program_counter + 1])], stdout)),
            0x01 => {
                registers[usize::from(bytes[program_counter + 1])] =
                    read_u64(bytes, program_counter + 2);
                program_counter += 10;
            }
            0x02 => {
                registers[usize::from(bytes[program_counter + 1])] =
                    registers[usize::from(bytes[program_counter + 2])];
                program_counter += 3;
            }
            0x03..=0x05 => {
                let destination = usize::from(bytes[program_counter + 1]);
                let right = registers[usize::from(bytes[program_counter + 2])];
                registers[destination] = match bytes[program_counter] {
                    0x03 => registers[destination].wrapping_add(right),
                    0x04 => registers[destination].wrapping_sub(right),
                    0x05 => registers[destination].wrapping_mul(right),
                    _ => unreachable!(),
                };
                program_counter += 3;
            }
            0x06 | 0x07 => {
                let destination = usize::from(bytes[program_counter + 1]);
                let left_operand = registers[destination] as i64;
                let right_operand = registers[usize::from(bytes[program_counter + 2])] as i64;
                if right_operand == 0 || (left_operand == i64::MIN && right_operand == -1) {
                    return Err(());
                }
                registers[destination] = if bytes[program_counter] == 0x06 {
                    (left_operand / right_operand) as u64
                } else {
                    (left_operand % right_operand) as u64
                };
                program_counter += 3;
            }
            0x08 => {
                let destination = usize::from(bytes[program_counter + 1]);
                let address = registers[usize::from(bytes[program_counter + 2])] as usize;
                if address >= memory.len() {
                    return Err(());
                }
                registers[destination] = u64::from(memory[address]);
                program_counter += 3;
            }
            0x09 => {
                let address = registers[usize::from(bytes[program_counter + 1])] as usize;
                let source_value = registers[usize::from(bytes[program_counter + 2])];
                if address >= memory.len() {
                    return Err(());
                }
                memory[address] = (source_value & 0xff) as u8;
                program_counter += 3;
            }
            0x0a => {
                let destination = usize::from(bytes[program_counter + 1]);
                let address = registers[usize::from(bytes[program_counter + 2])] as usize;
                if address + 8 > memory.len() {
                    return Err(());
                }
                registers[destination] = read_u64(&memory, address);
                program_counter += 3;
            }
            0x0b => {
                let address = registers[usize::from(bytes[program_counter + 1])] as usize;
                let source_value = registers[usize::from(bytes[program_counter + 2])];
                if address + 8 > memory.len() {
                    return Err(());
                }
                memory[address..address + 8].copy_from_slice(&source_value.to_le_bytes());
                program_counter += 3;
            }
            0x0c => program_counter = read_u64(bytes, program_counter + 1) as usize,
            0x0d => {
                let condition = registers[usize::from(bytes[program_counter + 1])];
                let target = read_u64(bytes, program_counter + 2) as usize;
                program_counter = if condition == 0 {
                    target
                } else {
                    program_counter + 10
                };
            }
            0x0f => {
                let left_operand = registers[usize::from(bytes[program_counter + 1])] as i64;
                let right_operand = registers[usize::from(bytes[program_counter + 2])] as i64;
                let target = read_u64(bytes, program_counter + 3) as usize;
                program_counter = if left_operand < right_operand {
                    target
                } else {
                    program_counter + 11
                };
            }
            0x10 => {
                let left_operand = registers[usize::from(bytes[program_counter + 1])];
                let right_operand = registers[usize::from(bytes[program_counter + 2])];
                let target = read_u64(bytes, program_counter + 3) as usize;
                program_counter = if left_operand == right_operand {
                    target
                } else {
                    program_counter + 11
                };
            }
            0x12 => {
                stdout.push((registers[usize::from(bytes[program_counter + 1])] & 0xff) as u8);
                program_counter += 2;
            }
            0x13 => {
                let target = read_u64(bytes, program_counter + 1) as usize;
                return_stack.push(program_counter + 9);
                program_counter = target;
            }
            0x14 => program_counter = return_stack.pop().ok_or(())?,
            0xff => return Err(()),
            opcode => panic!("unexpected opcode {opcode:#x} at pc {program_counter}"),
        }
    }
    Err(())
}

#[test]
fn swapped_arguments_are_staged_before_touching_parameter_registers() {
    let mut selected = selector();
    let first = value_id(1);
    let second = value_id(2);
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
    let integer = signed_integer(64);
    let divisor = value_id(2);
    let mut selected = selector();
    selected
        .arithmetic(
            Operator::Remainder,
            false,
            integer,
            value_id(3),
            value_id(1),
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
    let u64_ty = unsigned_integer(64);
    let left = value_id(1);
    let right = value_id(2);
    let output = value_id(3);

    let mut division_selector = selector();
    division_selector
        .arithmetic(Operator::Divide, true, u64_ty, output, left, right)
        .unwrap();
    let mut remainder_selector = selector();
    remainder_selector
        .arithmetic(Operator::Remainder, true, u64_ty, output, left, right)
        .unwrap();

    for (numerator, denominator) in [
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
        assert_eq!(
            eval_selected(
                &division_selector.code,
                &[(left, numerator), (right, denominator)],
                output
            ),
            Ok(numerator / denominator),
            "u64 div {numerator} / {denominator}"
        );
        assert_eq!(
            eval_selected(
                &remainder_selector.code,
                &[(left, numerator), (right, denominator)],
                output
            ),
            Ok(numerator % denominator),
            "u64 rem {numerator} % {denominator}"
        );
    }
    // Zero divisor fails closed with Trap.
    assert_eq!(
        eval_selected(&division_selector.code, &[(left, 42), (right, 0)], output),
        Err(())
    );
}

#[test]
fn wrapping_63_bit_arithmetic_avoids_signed_min_modulus() {
    let left = value_id(1);
    let right = value_id(2);
    let output = value_id(3);

    let mut unsigned_add = selector();
    unsigned_add
        .arithmetic(
            Operator::Add,
            true,
            unsigned_integer(63),
            output,
            left,
            right,
        )
        .unwrap();
    let u63_max = (1u64 << 63) - 1;
    assert_eq!(
        eval_selected(&unsigned_add.code, &[(left, u63_max), (right, 1)], output),
        Ok(0)
    );
    assert_eq!(
        eval_selected(&unsigned_add.code, &[(left, u63_max), (right, 5)], output),
        Ok(4)
    );

    let mut signed_add = selector();
    signed_add
        .arithmetic(Operator::Add, true, signed_integer(63), output, left, right)
        .unwrap();
    let i63_max = ((1i64 << 62) - 1) as u64;
    let i63_min = (-(1i64 << 62)) as u64;
    assert_eq!(
        eval_selected(&signed_add.code, &[(left, i63_max), (right, 1)], output),
        Ok(i63_min)
    );
    assert_eq!(
        eval_selected(
            &signed_add.code,
            &[(left, i63_min), (right, (-1i64) as u64)],
            output
        ),
        Ok(i63_max)
    );
}

#[test]
fn bitwise_operations_match_two_complement_semantics_across_widths() {
    let left = value_id(1);
    let right = value_id(2);
    let output = value_id(3);
    let u64_ty = unsigned_integer(64);
    let sample_left = 0xf012_3456_789a_bcdeu64;
    let sample_right = 0x89ab_cdef_0123_4567u64;

    for (operation, compute) in [
        (
            integer::BitwiseOp::And,
            (|lhs, rhs| lhs & rhs) as fn(u64, u64) -> u64,
        ),
        (integer::BitwiseOp::Or, |lhs, rhs| lhs | rhs),
        (integer::BitwiseOp::Xor, |lhs, rhs| lhs ^ rhs),
    ] {
        let mut bitwise_selector = selector();
        bitwise_selector
            .bitwise(operation, u64_ty, output, left, right)
            .unwrap();
        for (lhs, rhs) in [
            (sample_left, sample_right),
            (0, u64::MAX),
            (u64::MAX, u64::MAX),
            (1 << 63, 1 << 63),
            (u64::MAX, 1),
            (1 << 63, (1 << 63) - 1),
        ] {
            assert_eq!(
                eval_selected(&bitwise_selector.code, &[(left, lhs), (right, rhs)], output),
                Ok(compute(lhs, rhs))
            );
        }
    }

    // Bitwise NOT across u64, u8, and i8.
    for (integer_type, input, expected) in [
        (u64_ty, sample_left, !sample_left),
        (unsigned_integer(8), 0x0f, 0xf0),
        (signed_integer(8), (-128i64) as u64, 127),
        (signed_integer(8), 0, (-1i64) as u64),
    ] {
        let mut not_selector = selector();
        not_selector
            .bitwise_not(integer_type, output, left)
            .unwrap();
        assert_eq!(
            eval_selected(&not_selector.code, &[(left, input)], output),
            Ok(expected)
        );
    }
}

#[test]
fn shifts_handle_64_bit_signed_unsigned_and_non_power_of_two_wrapping_counts() {
    let (value, count, output) = (value_id(1), value_id(2), value_id(3));
    let (u64_ty, i64_ty, u24_ty, i8_ty) = (
        unsigned_integer(64),
        signed_integer(64),
        unsigned_integer(24),
        signed_integer(8),
    );

    #[rustfmt::skip]
    let shift_cases: &[(bool, bool, IntegerType, bool, &[(u64, u64, u64)])] = &[
        // u64 wrapping left & logical right shifts.
        (false, true, u64_ty, false, &[(1, 63, 1u64 << 63), (0x1234, 64, 0x1234)]),
        (true,  true, u64_ty, false, &[(u64::MAX, 1, u64::MAX >> 1), (1u64 << 63, 63, 1), (1u64 << 63, 0, 1u64 << 63)]),
        // i64 arithmetic right shift (negative and positive).
        (true, false, i64_ty, false, &[
            (i64::MIN as u64, 1, (i64::MIN >> 1) as u64), (i64::MIN as u64, 63, (-1i64) as u64),
            ((-3i64) as u64, 1, (-2i64) as u64), (9, 1, 4),
        ]),
        // Non-power-of-two u24 wrapping shift: (-1).rem_euclid(24)=23, i64::MIN.rem_euclid(24)=16, u64::MAX%24=15.
        (false, true, u24_ty, true,  &[(1, (-1i64) as u64, 1u64 << 23), (1, i64::MIN as u64, 1u64 << 16)]),
        (false, true, u24_ty, false, &[(1, u64::MAX, 1u64 << 15)]),
        // Narrow signed i8 wrapping left shift wraps to signed range.
        (false, true, i8_ty,  false, &[(1, 7, (-128i64) as u64)]),
    ];
    for &(is_right, is_logical, integer_type, signed_count, vectors) in shift_cases {
        let mut shift_selector = selector();
        shift_selector
            .shift(
                is_right,
                is_logical,
                integer_type,
                signed_count,
                output,
                value,
                count,
            )
            .unwrap();
        for &(operand_value, shift_count, expected) in vectors {
            assert_eq!(
                eval_selected(
                    &shift_selector.code,
                    &[(value, operand_value), (count, shift_count)],
                    output
                ),
                Ok(expected)
            );
        }
    }
}

#[test]
fn saturating_arithmetic_executes_all_operators_and_carriers() {
    use legalized_operations::LegalizedSaturatingOperator as Sat;
    use optimization_core::AcceptedObligationFactIdentity;

    let (left, right, output) = (value_id(1), value_id(2), value_id(3));
    let dummy_div = Sat::Divide {
        obligation: obligation_id(1),
        accepted_fact: AcceptedObligationFactIdentity::from_canonical_bytes(b"nz"),
    };
    let dummy_rem = Sat::Remainder {
        obligation: obligation_id(1),
        accepted_fact: AcceptedObligationFactIdentity::from_canonical_bytes(b"nz"),
    };
    let u63_max = (1u64 << 63) - 1;
    let i63_max = ((1i64 << 62) - 1) as u64;
    let i63_min = (-(1i64 << 62)) as u64;

    #[rustfmt::skip]
    let cases = [
        // Narrow u8 & i8
        (Sat::Add,      false,  8u16, 250u64,                  20u64,            255u64),
        (Sat::Subtract, false,  8,    5,                       20,               0),
        (Sat::Multiply, false,  8,    20,                      20,               255),
        (Sat::Add,      true,   8,    120,                     20,               127),
        (Sat::Subtract, true,   8,    (-120i64) as u64,        20,               (-128i64) as u64),
        (Sat::Multiply, true,   8,    (-128i64) as u64,        (-1i64) as u64,   127),
        (dummy_div,     true,   8,    (-128i64) as u64,        (-1i64) as u64,   127),
        (dummy_rem,     true,   8,    (-128i64) as u64,        (-1i64) as u64,   0),
        // u32 (uses wide mul_wide_checked) & i32 (fits in signed i64)
        (Sat::Multiply, false, 32,    100_000,                 100_000,          u64::from(u32::MAX)),
        (Sat::Multiply, false, 32,    65_535,                  65_535,           65_535 * 65_535),
        (Sat::Multiply, true,  32,    i64::from(i32::MIN) as u64, (-1i64) as u64, i64::from(i32::MAX) as u64),
        // u63 & i63
        (Sat::Add,      false, 63,    u63_max,                 1,                u63_max),
        (Sat::Add,      false, 63,    u63_max - 5,             3,                u63_max - 2),
        (Sat::Subtract, false, 63,    3,                       10,               0),
        (Sat::Subtract, false, 63,    10,                      3,                7),
        (Sat::Multiply, false, 63,    1u64 << 32,              1u64 << 32,       u63_max),
        (Sat::Add,      true,  63,    i63_max,                 1,                i63_max),
        (Sat::Subtract, true,  63,    i63_min,                 1,                i63_min),
        (Sat::Multiply, true,  63,    i63_min,                 (-1i64) as u64,   i63_max),
        // u64
        (Sat::Add,      false, 64,    u64::MAX,                1,                u64::MAX),
        (Sat::Add,      false, 64,    u64::MAX - 5,            5,                u64::MAX),
        (Sat::Subtract, false, 64,    10,                      20,               0),
        (Sat::Subtract, false, 64,    u64::MAX,                1,                u64::MAX - 1),
        (Sat::Multiply, false, 64,    u64::MAX,                1,                u64::MAX),
        (Sat::Multiply, false, 64,    u64::MAX,                2,                u64::MAX),
        (Sat::Multiply, false, 64,    u64::MAX,                0,                0),
        (Sat::Multiply, false, 64,    1u64 << 32,              1u64 << 32,       u64::MAX),
        (dummy_div,     false, 64,    u64::MAX,                2,                u64::MAX / 2),
        (dummy_rem,     false, 64,    u64::MAX,                3,                0),
        // i64
        (Sat::Add,      true,  64,    i64::MAX as u64,         1,                i64::MAX as u64),
        (Sat::Add,      true,  64,    i64::MIN as u64,         (-1i64) as u64,   i64::MIN as u64),
        (Sat::Add,      true,  64,    0,                       i64::MIN as u64,  i64::MIN as u64),
        (Sat::Subtract, true,  64,    i64::MIN as u64,         1,                i64::MIN as u64),
        (Sat::Subtract, true,  64,    0,                       i64::MIN as u64,  i64::MAX as u64),
        (Sat::Subtract, true,  64,    (-1i64) as u64,          i64::MIN as u64,  i64::MAX as u64),
        (Sat::Multiply, true,  64,    i64::MIN as u64,         (-1i64) as u64,   i64::MAX as u64),
        (Sat::Multiply, true,  64,    i64::MIN as u64,         1,                i64::MIN as u64),
        (Sat::Multiply, true,  64,    i64::MIN as u64,         0,                0),
        (Sat::Multiply, true,  64,    (-(1i64 << 32)) as u64,  (-(1i64 << 31)) as u64, i64::MAX as u64),
        (Sat::Multiply, true,  64,    (-(1i64 << 32)) as u64,  (1i64 << 31) as u64,    i64::MIN as u64),
        (dummy_div,     true,  64,    i64::MIN as u64,         (-1i64) as u64,   i64::MAX as u64),
        (dummy_div,     true,  64,    (-7i64) as u64,          (-1i64) as u64,   7),
        (dummy_rem,     true,  64,    i64::MIN as u64,         (-1i64) as u64,   0),
    ];
    for (operation, signed, bits, lhs, rhs, expected) in cases {
        let integer_type = if signed {
            signed_integer(bits)
        } else {
            unsigned_integer(bits)
        };
        let mut saturating_selector = selector();
        saturating_selector
            .saturating_binary(operation, integer_type, output, left, right)
            .unwrap();
        assert_eq!(
            eval_selected(
                &saturating_selector.code,
                &[(left, lhs), (right, rhs)],
                output
            )
            .unwrap(),
            expected
        );
    }
}

#[test]
fn trapping_operations_execute_and_trap_across_all_forms() {
    use target_vocabulary::{SaturatingCarrier as Carrier, TrappingForm, TrappingOperation as Op};

    let (left, right, output) = (value_id(1), value_id(2), value_id(3));

    // Add / Sub / Mul / Div / Rem / ShiftLeft / ShiftRight
    #[rustfmt::skip]
    let binary_cases = [
        (Op::Add,        Carrier::I8,  100u64,           27u64,          Ok(127u64)),
        (Op::Add,        Carrier::I8,  100,              28,             Err(())),
        (Op::Subtract,   Carrier::U8,  5,                5,              Ok(0)),
        (Op::Subtract,   Carrier::U8,  5,                6,              Err(())),
        (Op::Add,        Carrier::U64, u64::MAX - 1,     1,              Ok(u64::MAX)),
        (Op::Add,        Carrier::U64, u64::MAX,         1,              Err(())),
        (Op::Subtract,   Carrier::U64, 0,                1,              Err(())),
        (Op::Add,        Carrier::I64, i64::MAX as u64,  1,              Err(())),
        (Op::Subtract,   Carrier::I64, i64::MIN as u64,  1,              Err(())),
        (Op::Multiply,   Carrier::U32, 65_535,           65_535,         Ok(65_535 * 65_535)),
        (Op::Multiply,   Carrier::U32, 65_536,           65_536,         Err(())),
        (Op::Multiply,   Carrier::I64, i64::MIN as u64,  1,              Ok(i64::MIN as u64)),
        (Op::Multiply,   Carrier::I64, i64::MIN as u64,  (-1i64) as u64, Err(())),
        (Op::Multiply,   Carrier::U64, u64::MAX,         2,              Err(())),
        (Op::Divide,     Carrier::U64, u64::MAX,         3,              Ok(u64::MAX / 3)),
        (Op::Divide,     Carrier::U64, 42,               0,              Err(())),
        (Op::Remainder,  Carrier::U64, 42,               0,              Err(())),
        (Op::Divide,     Carrier::I8,  (-128i64) as u64, (-1i64) as u64, Err(())),
        (Op::Remainder,  Carrier::I8,  (-128i64) as u64, (-1i64) as u64, Err(())),
        (Op::Divide,     Carrier::I64, i64::MIN as u64,  (-1i64) as u64, Err(())),
        (Op::Remainder,  Carrier::I64, i64::MIN as u64,  (-1i64) as u64, Err(())),
        (Op::Remainder,  Carrier::I64, (-7i64) as u64,   (-1i64) as u64, Ok(0)),
        (Op::ShiftLeft,  Carrier::U8,  1,                7,              Ok(128)),
        (Op::ShiftLeft,  Carrier::U8,  2,                7,              Err(())),
        (Op::ShiftLeft,  Carrier::U8,  1,                8,              Err(())),
        (Op::ShiftLeft,  Carrier::U8,  1,                (-1i64) as u64, Err(())),
        (Op::ShiftLeft,  Carrier::I8,  (-1i64) as u64,   7,              Ok((-128i64) as u64)),
        (Op::ShiftLeft,  Carrier::I8,  1,                7,              Err(())),
        (Op::ShiftLeft,  Carrier::U64, 1,                63,             Ok(1u64 << 63)),
        (Op::ShiftLeft,  Carrier::U64, 2,                63,             Err(())),
        (Op::ShiftLeft,  Carrier::I64, (-1i64) as u64,   63,             Ok(i64::MIN as u64)),
        (Op::ShiftLeft,  Carrier::I64, 1,                63,             Err(())),
        (Op::ShiftRight, Carrier::U64, 1u64 << 63,       63,             Ok(1)),
        (Op::ShiftRight, Carrier::U64, 1,                64,             Err(())),
        (Op::ShiftRight, Carrier::I64, i64::MIN as u64,  63,             Ok((-1i64) as u64)),
    ];
    for (operation, carrier, lhs, rhs, expected) in binary_cases {
        let mut trapping_selector = selector();
        trapping_selector
            .trapping_binary(TrappingForm { operation, carrier }, output, left, right)
            .unwrap();
        assert_eq!(
            eval_selected(
                &trapping_selector.code,
                &[(left, lhs), (right, rhs)],
                output
            ),
            expected
        );
    }

    // Convert (signed <-> unsigned, narrow <-> wide)
    #[rustfmt::skip]
    let convert_cases = [
        (Carrier::I64, Carrier::U8,  255u64,           Ok(255u64)),
        (Carrier::I64, Carrier::U8,  256,              Err(())),
        (Carrier::I64, Carrier::U8,  (-1i64) as u64,   Err(())),
        (Carrier::I64, Carrier::U64, i64::MAX as u64,  Ok(i64::MAX as u64)),
        (Carrier::I64, Carrier::U64, (-1i64) as u64,   Err(())),
        (Carrier::U64, Carrier::I64, i64::MAX as u64,  Ok(i64::MAX as u64)),
        (Carrier::U64, Carrier::I64, 1u64 << 63,       Err(())),
        (Carrier::U64, Carrier::I8,  127,              Ok(127)),
        (Carrier::U64, Carrier::I8,  128,              Err(())),
        (Carrier::I64, Carrier::I8,  (-128i64) as u64, Ok((-128i64) as u64)),
        (Carrier::I64, Carrier::I8,  (-129i64) as u64, Err(())),
    ];
    for (source, target, input, expected) in convert_cases {
        let mut convert_selector = selector();
        convert_selector
            .trapping_convert(
                TrappingForm {
                    operation: Op::Convert {
                        source: source.sign(),
                    },
                    carrier: target,
                },
                source,
                output,
                left,
            )
            .unwrap();
        assert_eq!(
            eval_selected(&convert_selector.code, &[(left, input)], output),
            expected
        );
    }
}

#[test]
fn bit_operations_execute_clz_ctz_and_bswap() {
    use semantic_vocabulary::ScalarBitOperation as BitOp;

    let (input, output) = (value_id(1), value_id(2));

    #[rustfmt::skip]
    let narrow_cases = [
        // LeadingZeros across u8, u32, u64
        (BitOp::LeadingZeros,   8u16, 0u64,                  8u64),
        (BitOp::LeadingZeros,   8,    1,                     7),
        (BitOp::LeadingZeros,   8,    0x80,                  0),
        (BitOp::LeadingZeros,  32,    0,                     32),
        (BitOp::LeadingZeros,  32,    0x0010_0000,           11),
        (BitOp::LeadingZeros,  64,    0,                     64),
        (BitOp::LeadingZeros,  64,    1,                     63),
        (BitOp::LeadingZeros,  64,    1u64 << 63,            0),
        // TrailingZeros across u8, u32, u64
        (BitOp::TrailingZeros,  8,    0,                     8),
        (BitOp::TrailingZeros,  8,    1,                     0),
        (BitOp::TrailingZeros,  8,    0x80,                  7),
        (BitOp::TrailingZeros, 32,    0,                     32),
        (BitOp::TrailingZeros, 32,    0x0010_0000,           20),
        (BitOp::TrailingZeros, 64,    0,                     64),
        (BitOp::TrailingZeros, 64,    1u64 << 63,            63),
        (BitOp::TrailingZeros, 64,    u64::MAX,              0),
        // SwapBytes across u8, u16, u32, u64
        (BitOp::SwapBytes,      8,    0xab,                  0xab),
        (BitOp::SwapBytes,     16,    0x1234,                0x3412),
        (BitOp::SwapBytes,     32,    0x1234_5678,           0x7856_3412),
        (BitOp::SwapBytes,     64,    0x8102_0304_0506_0708, 0x0807_0605_0403_0281),
        (BitOp::SwapBytes,     64,    0x0123_4567_89ab_cdef, 0xefcd_ab89_6745_2301),
    ];
    for (operation, bits, sample, expected) in narrow_cases {
        let mut bit_selector = selector();
        bit_selector
            .bit_op(operation, unsigned_integer(bits), output, input)
            .unwrap();
        assert_eq!(
            eval_selected(&bit_selector.code, &[(input, sample)], output).unwrap(),
            expected
        );
    }

    // Signed bit_op and non-byte-multiple SwapBytes fail closed.
    assert!(
        selector()
            .bit_op(BitOp::LeadingZeros, signed_integer(32), output, input)
            .is_err()
    );
    assert!(
        selector()
            .bit_op(BitOp::SwapBytes, unsigned_integer(24), output, input)
            .is_err()
    );

    // 128-bit u128 LeadingZeros, TrailingZeros, CountOnes, and SwapBytes on Alpha VM.
    let u128_ty = unsigned_integer(128);
    let (wide_input, wide_output) = (value_id(10), value_id(11));
    #[rustfmt::skip]
    let wide_cases = [
        (BitOp::LeadingZeros,  0u128,                                       128u64),
        (BitOp::LeadingZeros,  1,                                           127),
        (BitOp::LeadingZeros,  1u128 << 64,                                 63),
        (BitOp::LeadingZeros,  1u128 << 127,                                0),
        (BitOp::TrailingZeros, 0,                                           128),
        (BitOp::TrailingZeros, 1,                                           0),
        (BitOp::TrailingZeros, 1u128 << 64,                                 64),
        (BitOp::TrailingZeros, 1u128 << 127,                                127),
        (BitOp::CountOnes,     0,                                           0),
        (BitOp::CountOnes,     u128::MAX,                                   128),
        (BitOp::CountOnes,     0x0123_4567_89ab_cdef_fedc_ba98_7654_3210,   64),
    ];
    for (operation, sample, expected) in wide_cases {
        let mut wide_selector = selector();
        wide_selector.set_wide_values([(wide_input, 0)]);
        wide_selector
            .wide_constant(
                wide_input,
                semantic_vocabulary::IntegerValue::Unsigned(sample),
            )
            .unwrap();
        wide_selector
            .bit_op(operation, u128_ty, wide_output, wide_input)
            .unwrap();
        assert_eq!(
            eval_selected_with_locals(&wide_selector.code, &[], wide_output, 2).unwrap(),
            expected
        );
    }

    let mut swap_selector = selector();
    swap_selector.set_wide_values([(wide_input, 0), (wide_output, 2)]);
    let sample = 0x0102_0304_0506_0708_1112_1314_1516_1718u128;
    swap_selector
        .wide_constant(
            wide_input,
            semantic_vocabulary::IntegerValue::Unsigned(sample),
        )
        .unwrap();
    swap_selector
        .bit_op(BitOp::SwapBytes, u128_ty, wide_output, wide_input)
        .unwrap();
    assert_eq!(
        eval_wide_slot(&swap_selector.code, &[], 2, 4),
        sample.swap_bytes()
    );
}

#[test]
fn allocation_sees_rewritten_successors_and_preserves_parallel_copies() {
    let machine = selector().machine;
    let jump = |index| Instruction::Jump(Label::Block(machine, block_id(index)));
    let block = |index, target| Block {
        id: block_id(index),
        parameters: vec![],
        has_structural_parameters: false,
        code: vec![
            Instruction::Label(Label::Block(machine, block_id(index))),
            jump(target),
        ],
    };
    let argument = value_id(1);
    let parameter = value_id(2);
    let mut entry = block(1, 2);
    entry.parameters.push(argument);
    let mut transfer = block(4, 5);
    transfer.code.splice(
        1..1,
        [
            Instruction::Mov(Fixed(128), Value(argument)),
            Instruction::Mov(Value(parameter), Fixed(128)),
        ],
    );
    let mut receiver = block(5, 1);
    receiver.parameters.push(parameter);
    let mut function = SelectedFunction {
        machine,
        locals: 0,
        entry: block_id(1),
        prologue: vec![],
        blocks: vec![entry, block(2, 3), block(3, 4), transfer, receiver],
        indirect_targets: vec![],
        uses_indirect_dispatch: false,
    };
    function.optimize();
    let (code, accesses) = function.into_allocation_input();
    assert_eq!(code[1], jump(4));
    assert_eq!(accesses[0].successors, [block_id(4)]);
    assert_eq!(accesses[3].instructions[0].reads, [argument]);
    assert_eq!(accesses[3].successors, [block_id(5)]);
    assert_eq!(accesses[4].parameters, [parameter]);
    assert_eq!(accesses[4].successors, [block_id(1)]);
}

#[test]
fn scalar_representation_view_handles_boolean_byte_and_rejects_invalid_pairs() {
    use semantic_vocabulary::IeeeFloatFormat;

    let source = value_id(1);
    let destination = value_id(2);
    let u8_ty = closed_unsigned(8);
    let i8_ty = closed_signed(8);
    let u16_ty = closed_unsigned(16);
    let f32_ty = closed_float(IeeeFloatFormat::Binary32);
    let u64_ty = closed_unsigned(64);

    // Positive twins: bool -> u8, bool -> i8, u8 -> bool, i8 -> bool.
    for (from, to) in [
        (
            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            u8_ty,
        ),
        (
            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            i8_ty,
        ),
        (
            u8_ty,
            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
        (
            i8_ty,
            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ),
    ] {
        for bit in [0u64, 1u64] {
            let mut view_selector = selector();
            view_selector
                .scalar_representation_view(from, to, destination, source)
                .unwrap();
            assert_eq!(
                eval_selected(&view_selector.code, &[(source, bit)], destination).unwrap(),
                bit
            );
        }
    }

    // Negative twins: mismatched widths (bool -> u16, f32 -> u64).
    assert!(
        selector()
            .scalar_representation_view(
                ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                u16_ty,
                destination,
                source
            )
            .is_err()
    );
    assert!(
        selector()
            .scalar_representation_view(f32_ty, u64_ty, destination, source)
            .is_err()
    );
}

#[test]
fn sorted_local_address_and_return_cleanup_and_invoke_no_normal_select_cleanly() {
    use legalized_operations::LegalizedScalarReturnValue;
    use semantic_vocabulary::OperationId;
    use target_vocabulary::CallSiteOwner;

    // Sorted locals resolve sparse PlaceIds to their original slot indices.
    let mut local_selector = selector();
    let place10 = place_id(10);
    let place2 = place_id(2);
    let place7 = place_id(7);
    local_selector.set_locals([(place2, 1), (place7, 2), (place10, 0)]);
    local_selector.local_address(place10).unwrap();
    local_selector.local_address(place2).unwrap();
    local_selector.local_address(place7).unwrap();
    assert_eq!(
        local_selector.code,
        [
            Instruction::LocalAddress(0),
            Instruction::LocalAddress(1),
            Instruction::LocalAddress(2),
        ]
    );
    assert!(local_selector.local_address(place_id(99)).is_err());

    let callee = machine_id(2);

    // InvokeNoNormal emits direct Call followed by Trap.
    let mut no_normal_selector = selector();
    no_normal_selector
        .invoke_no_normal(&empty_alpha_call(callee))
        .unwrap();
    assert_eq!(
        no_normal_selector.code,
        [
            Instruction::Call(Label::Function(callee)),
            Instruction::Trap
        ]
    );

    // ReturnCleanup runs cleanup calls before moving the return value, leaving frame, and returning.
    let return_value = value_id(5);
    let mut cleanup_selector = selector();
    cleanup_selector
        .return_cleanup(
            &LegalizedScalarReturnValue::Value {
                value: return_value,
                scalar_type: closed_unsigned(64),
            },
            &[(
                CallSiteOwner::Operation(OperationId::new(2).unwrap()),
                empty_alpha_call(callee),
            )],
        )
        .unwrap();
    assert_eq!(
        cleanup_selector.code,
        [
            Instruction::Call(Label::Function(callee)),
            Instruction::Mov(RESULT, Value(return_value)),
            Instruction::LeaveFrame,
            Instruction::Return,
        ]
    );
}

#[test]
fn local_scalar_arrays_round_trip_signed_and_unsigned_widths_and_edge_cleanups() {
    use calling_conventions::terminal_layout::StructuralLayouts;
    use legalized_operations::LegalizedScalarSuccessor;
    use semantic_vocabulary::{EdgeId, OperationId, ScalarType};
    use target_vocabulary::{CallSiteOwner, ValueBinding};

    let make_array_storage = |scalar: ScalarType, len: u64| {
        let (leaf_id, array_id) = (type_id(1), type_id(2));
        let rows = [
            primitive_scalar_type(leaf_id, scalar),
            fixed_array_type(array_id, leaf_id, len),
        ];
        StructuralLayouts::new(&rows)
            .unwrap()
            .scalar_array_storage(array_id)
            .unwrap()
    };

    let place = place_id(1);

    // Test 1-, 2-, 4-, and 8-byte signed and unsigned arrays with fixed-index
    // establish, runtime-index store, and fixed-index readback.
    #[rustfmt::skip]
    let cases: &[(ScalarType, u8, u32, [u64; 3], u64)] = &[
        (unsigned_scalar(8),  1, 1, [0, 127, 255],                                        201),
        (signed_scalar(8),    1, 1, [(-128i64) as u64, (-1i64) as u64, 127],              (-42i64) as u64),
        (unsigned_scalar(16), 2, 2, [0, 0x1234, 0xffff],                                  0xabcd),
        (signed_scalar(16),   2, 2, [(-32768i64) as u64, (-1i64) as u64, 32767],          (-12345i64) as u64),
        (unsigned_scalar(32), 4, 4, [0, 0x1234_5678, 0xffff_ffff],                        0xdead_beef),
        (signed_scalar(32),   4, 4, [(i32::MIN as i64) as u64, (-1i64) as u64, i32::MAX as u64], (-987_654_321i64) as u64),
        (unsigned_scalar(64), 8, 8, [0, 0x0123_4567_89ab_cdef, u64::MAX],                 0xfedc_ba98_7654_3210),
        (signed_scalar(64),   8, 8, [i64::MIN as u64, (-1i64) as u64, i64::MAX as u64],   (-999_999_999_999i64) as u64),
    ];

    for &(scalar, byte_size, stride, initial_values, overwrite_value) in cases {
        let storage = make_array_storage(scalar, 3);
        let words = (storage.shape().byte_size as usize)
            .div_ceil(WORD_BYTES as usize)
            .max(1);
        let new_array_selector = || {
            let mut instance = selector();
            instance.set_local_slots(&[(1, 0)]);
            instance.set_array_locals([(place, storage)]);
            instance
                .establish_scalar_array(place, &[value_id(1), value_id(2), value_id(3)], storage)
                .unwrap();
            instance
        };
        let mut fixed_selector = new_array_selector();
        // Fixed-index readback of element 0 (tests negative MIN values).
        fixed_selector
            .read_local_scalar_array(
                place,
                &[StructuralPathSegment::FixedIndex(0)],
                &[],
                value_id(6),
            )
            .unwrap();
        let fixed_result = eval_selected_with_locals(
            &fixed_selector.code,
            &[
                (value_id(1), initial_values[0]),
                (value_id(2), initial_values[1]),
                (value_id(3), initial_values[2]),
            ],
            value_id(6),
            words,
        )
        .unwrap();
        assert_eq!(
            fixed_result, initial_values[0],
            "fixed read elem 0 for {scalar:?}"
        );

        // Runtime-index store into index 1, then runtime-index read of index 1.
        let mut runtime_selector = new_array_selector();
        let obligation = obligation_id(1);
        let runtime_operand = runtime_index_operand(value_id(4), stride, 3, obligation);
        let runtime_path = [StructuralPathSegment::RuntimeIndex {
            index: value_id(4),
            obligation,
        }];
        runtime_selector
            .store_local_scalar_array(
                place,
                &runtime_path,
                &[runtime_operand],
                value_id(5),
                0,
                byte_size,
            )
            .unwrap();
        runtime_selector
            .read_local_scalar_array(place, &runtime_path, &[runtime_operand], value_id(6))
            .unwrap();
        let runtime_result = eval_selected_with_locals(
            &runtime_selector.code,
            &[
                (value_id(1), initial_values[0]),
                (value_id(2), initial_values[1]),
                (value_id(3), initial_values[2]),
                (value_id(4), 1),
                (value_id(5), overwrite_value),
            ],
            value_id(6),
            words,
        )
        .unwrap();
        assert_eq!(
            runtime_result, overwrite_value,
            "runtime store/read for {scalar:?}"
        );
    }

    // Fail-closed controls: out-of-bounds fixed index, wrong store width, unknown place.
    let u16_storage = make_array_storage(unsigned_scalar(16), 2);
    let mut bad_selector = selector();
    bad_selector.set_local_slots(&[(1, 0)]);
    bad_selector.set_array_locals([(place, u16_storage)]);
    assert!(
        bad_selector
            .read_local_scalar_array(
                place,
                &[StructuralPathSegment::FixedIndex(2)],
                &[],
                value_id(6)
            )
            .is_err()
    );
    assert!(
        bad_selector
            .store_local_scalar_array(
                place,
                &[StructuralPathSegment::FixedIndex(0)],
                &[],
                value_id(5),
                0,
                4
            )
            .is_err()
    );
    assert!(
        bad_selector
            .read_local_scalar_array(
                place_id(99),
                &[StructuralPathSegment::FixedIndex(0)],
                &[],
                value_id(6)
            )
            .is_err()
    );

    // Edge cleanup calls execute before parallel block-parameter copies and jump.
    let (callee, target_block) = (machine_id(2), block_id(4));
    let successor_edge = LegalizedScalarSuccessor {
        edge: EdgeId::new(1).unwrap(),
        target: target_block,
        bindings: vec![ValueBinding {
            parameter: value_id(2),
            argument: value_id(1),
            scalar_type: unsigned_scalar(64),
        }],
        structural_bindings: vec![],
        work: vec![].into(),
        cleanup_calls: vec![(
            CallSiteOwner::Operation(OperationId::new(3).unwrap()),
            empty_alpha_call(callee),
        )]
        .into(),
    };
    let mut edge_selector = selector();
    edge_selector.successor(&successor_edge).unwrap();
    assert_eq!(
        edge_selector.code,
        [
            Instruction::Call(Label::Function(callee)),
            Instruction::Mov(Fixed(FIRST_STAGING), Value(value_id(1))),
            Instruction::Mov(Value(value_id(2)), Fixed(FIRST_STAGING)),
            Instruction::Jump(Label::Block(machine_id(1), target_block)),
        ]
    );
}

#[test]
fn local_records_zeroing_and_byte_sequences_execute_on_alpha_vm() {
    use semantic_vocabulary::ScalarType;
    use terminal_psi::{
        BindingRelevance, StructuralAccess, StructuralArgument, StructuralFieldDeclaration,
        StructuralFieldType, TerminalIdentityIndex,
    };

    let (u8_closed, u32_closed) = (closed_unsigned(8), closed_unsigned(32));

    // Build a mixed-width packed record: (u8 @0, i16 @2, i32 @4, u64 @8, bool @16, erased).
    let record_id = type_id(1);
    let rows = vec![packed_record_type(
        record_id,
        vec![
            relevant_field(
                field_id(1),
                1,
                StructuralFieldType::Scalar(unsigned_scalar(8)),
            ),
            relevant_field(
                field_id(2),
                2,
                StructuralFieldType::Scalar(signed_scalar(16)),
            ),
            relevant_field(
                field_id(3),
                3,
                StructuralFieldType::Scalar(signed_scalar(32)),
            ),
            relevant_field(
                field_id(4),
                4,
                StructuralFieldType::Scalar(unsigned_scalar(64)),
            ),
            relevant_field(
                field_id(5),
                5,
                StructuralFieldType::Scalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            StructuralFieldDeclaration {
                declaration_identity: TerminalIdentityIndex(6),
                inline_carrier: None,
                id: field_id(6),
                identity: TerminalIdentityIndex(6),
                relevance: BindingRelevance::Erased,
                field_type: StructuralFieldType::Erased {
                    type_identity: TerminalIdentityIndex(99),
                    scalar: None,
                },
                storage: None,
            },
        ],
    )];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let mut record_fields = Vec::new();
    collect_record_fields(&resolver, place_id(1), record_id, &mut record_fields).unwrap();
    record_fields.sort_unstable_by_key(|&(key, _)| key);
    assert_eq!(record_fields.len(), 5);
    for (index, expected_offset) in [0, 2, 4, 8, 16].into_iter().enumerate() {
        assert_eq!(record_fields[index].1.offset, expected_offset);
    }

    // Establish, read every field (including negative signed i16/i32), then overwrite i32 and read back.
    let initializers = vec![
        scalar_initializer(field_id(1), value_id(1)),
        scalar_initializer(field_id(2), value_id(2)),
        RecordFieldInitializer {
            field: field_id(3),
            value: RecordFieldValue::PendingScalar { value: value_id(3) },
        },
        scalar_initializer(field_id(4), value_id(4)),
        RecordFieldInitializer {
            field: field_id(5),
            value: RecordFieldValue::Uninitialized,
        },
    ];
    #[rustfmt::skip]
    let inputs = [
        (1, 0xeau64), (2, (-12345i64) as u64), (3, (-987_654_321i64) as u64),
        (4, 0x0123_4567_89ab_cdef), (5, 1), (6, (-42i64) as u64),
        (7, 0), (8, 0), (9, 0), (10, 0),
    ];
    let mut read_selector = Selector {
        record_fields: record_fields.clone(),
        ..selector()
    };
    read_selector.set_local_slots(&[(1, 0)]);
    read_selector
        .establish_fields(place_id(1), None, &initializers)
        .unwrap();
    for (field, destination) in [(1, 7), (2, 8), (3, 9), (4, 10)] {
        read_selector
            .read_local_field(place_id(1), None, field_id(field), value_id(destination))
            .unwrap();
    }
    assert_eval_raw_outputs(
        &read_selector.code,
        &inputs,
        3,
        &[
            (7, 0xea),
            (8, (-12345i64) as u64),
            (9, (-987_654_321i64) as u64),
            (10, 0x0123_4567_89ab_cdef),
        ],
    );

    // Store bool into previously Uninitialized field 5 and overwrite i32 field 3.
    let mut store_selector = Selector {
        record_fields,
        ..selector()
    };
    store_selector.set_local_slots(&[(1, 0)]);
    store_selector
        .establish_fields(place_id(1), None, &initializers)
        .unwrap();
    store_selector
        .store_local_field(place_id(1), field_id(5), value_id(5), 16, 1)
        .unwrap();
    store_selector
        .store_local_field(place_id(1), field_id(3), value_id(6), 4, 4)
        .unwrap();
    store_selector
        .read_local_field(place_id(1), None, field_id(3), value_id(7))
        .unwrap();
    assert_eval_raw_outputs(&store_selector.code, &inputs, 3, &[(7, (-42i64) as u64)]);

    // Fail-closed controls for records: wrong offset, wrong width, projected structural init, unknown field.
    assert!(
        store_selector
            .store_local_field(place_id(1), field_id(3), value_id(6), 0, 4)
            .is_err()
    );
    assert!(
        store_selector
            .store_local_field(place_id(1), field_id(3), value_id(6), 4, 8)
            .is_err()
    );
    assert!(
        store_selector
            .read_local_field(place_id(1), None, field_id(6), value_id(7))
            .is_err()
    );
    assert!(
        store_selector
            .establish_fields(
                place_id(1),
                None,
                &[RecordFieldInitializer {
                    field: field_id(1),
                    value: RecordFieldValue::Structural(StructuralArgument {
                        place: place_id(2),
                        access: StructuralAccess::Owned,
                        path: vec![StructuralPathSegment::FixedIndex(0)].into(),
                    }),
                }],
            )
            .is_err()
    );

    // Cross the eight-word threshold, including a partial final word.
    for byte_size in [24u32, 64, 65, 80] {
        let words = (byte_size as usize).div_ceil(WORD_BYTES as usize);
        let mut zero_selector = selector();
        zero_selector.set_local_slots(&[(1, 0)]);
        // Dirty the first and last word before zeroing.
        zero_selector.local_address(place_id(1)).unwrap();
        zero_selector.code.extend([
            Instruction::Imm(RIGHT_SCRATCH, 0xdead_beef_cafe_babe),
            Instruction::Store(SCRATCH, RIGHT_SCRATCH),
            Instruction::Imm(AUXILIARY, (words as u64 - 1) * WORD_BYTES),
            Instruction::Add(SCRATCH, AUXILIARY),
            Instruction::Store(SCRATCH, RIGHT_SCRATCH),
        ]);
        zero_selector
            .zero_local_words(place_id(1), byte_size)
            .unwrap();
        // Read first and last word and OR-sum them; must be 0.
        zero_selector.local_address(place_id(1)).unwrap();
        zero_selector.code.extend([
            Instruction::Load(Value(value_id(1)), SCRATCH),
            Instruction::Imm(AUXILIARY, (words as u64 - 1) * WORD_BYTES),
            Instruction::Add(SCRATCH, AUXILIARY),
            Instruction::Load(RIGHT_SCRATCH, SCRATCH),
            Instruction::Add(Value(value_id(1)), RIGHT_SCRATCH),
        ]);
        assert_eq!(
            eval_selected_with_locals(&zero_selector.code, &[], value_id(1), words).unwrap(),
            0,
            "zero_local_words failed for {byte_size} bytes"
        );
    }

    // Local byte sequence literal (16-byte descriptor) + bounded owned buffer.
    let payload = b"Hello,Alpha";
    let mut byte_selector = selector();
    byte_selector.set_local_slots(&[(1, 0), (2, 4), (3, 7)]);
    let ro_view = LocalByteSequence::ViewSlot { writable: false };
    byte_selector.set_byte_locals([
        (place_id(1), ro_view),
        (
            place_id(2),
            LocalByteSequence::BoundedOwned { capacity: 16 },
        ),
        (place_id(3), ro_view),
    ]);
    byte_selector.set_value_type_ids(&[(3, u8_closed), (4, u32_closed)]);

    // Literal length + 4-byte LE chunk at index 6 ("Alph") + empty literal.
    byte_selector
        .establish_byte_sequence_literal(place_id(1), payload)
        .unwrap();
    byte_selector
        .establish_byte_sequence_literal(place_id(3), b"")
        .unwrap();
    byte_selector
        .byte_sequence_length(place_id(1), 8, value_id(5))
        .unwrap();
    byte_selector
        .byte_sequence_read(place_id(1), value_id(1), u32_closed, value_id(6))
        .unwrap();
    assert_eval_raw_outputs(
        &byte_selector.code,
        &[(1, 6), (5, 0), (6, 0)],
        9,
        &[(5, 11), (6, u64::from(u32::from_le_bytes(*b"Alph")))],
    );

    // Copy literal into BoundedOwned buffer, overwrite byte, check length and read back.
    let mut owned_selector = selector();
    owned_selector.places = byte_selector.places.clone();
    owned_selector.values = byte_selector.values.clone();
    owned_selector.zero_local_words(place_id(2), 24).unwrap();
    owned_selector
        .establish_byte_sequence_literal(place_id(1), payload)
        .unwrap();
    owned_selector
        .byte_sequence_length(place_id(1), 8, value_id(1))
        .unwrap();
    owned_selector
        .byte_sequence_store(place_id(2), place_id(1), value_id(1))
        .unwrap();
    owned_selector
        .byte_sequence_length(place_id(2), 0, value_id(6))
        .unwrap();
    owned_selector
        .byte_sequence_write(place_id(2), value_id(2), value_id(3))
        .unwrap();
    owned_selector
        .byte_sequence_read(place_id(2), value_id(2), u8_closed, value_id(5))
        .unwrap();
    assert_eval_raw_outputs(
        &owned_selector.code,
        &[(1, 0), (2, 10), (3, u64::from(b'!')), (5, 0), (6, 0)],
        9,
        &[(5, u64::from(b'!')), (6, 11)],
    );

    // Fail-closed controls for byte sequences: write to immutable literal, wrong length offset.
    assert!(
        owned_selector
            .byte_sequence_write(place_id(1), value_id(2), value_id(3))
            .is_err()
    );
    assert!(
        owned_selector
            .byte_sequence_length(place_id(1), 0, value_id(5))
            .is_err()
    );
    assert!(
        owned_selector
            .byte_sequence_length(place_id(2), 8, value_id(5))
            .is_err()
    );
}

#[test]
fn local_sums_case_dispatch_and_structural_copies_execute_on_alpha_vm() {
    use calling_conventions::{ConventionalSumCaseLayout, PackedFieldLayout, ValueShape};
    use terminal_psi::{
        StructuralAccess, StructuralArgument, StructuralFieldType, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    let (u8_scalar, i16_scalar, i32_scalar, u64_scalar) = (
        unsigned_scalar(8),
        signed_scalar(16),
        signed_scalar(32),
        unsigned_scalar(64),
    );
    let (i16_closed, i32_closed, u64_closed) =
        (closed_signed(16), closed_signed(32), closed_unsigned(64));

    let field_decl = |id: u32, field_type: StructuralFieldType| {
        relevant_field(field_id(u64::from(id)), id, field_type)
    };
    let (inner_id, sum_id, outer_id) = (type_id(1), type_id(2), type_id(3));
    let rows = vec![
        packed_record_type(
            inner_id,
            vec![
                field_decl(1, StructuralFieldType::Scalar(u64_scalar)),
                field_decl(2, StructuralFieldType::Scalar(i32_scalar)),
            ],
        ),
        structural_type(
            sum_id,
            2,
            StructuralTypeShape::Mixed {
                fields: vec![field_decl(10, StructuralFieldType::Scalar(u8_scalar))],
                cases: vec![
                    case_decl(1, 100, vec![]),
                    case_decl(
                        2,
                        101,
                        vec![
                            field_decl(11, StructuralFieldType::Scalar(i16_scalar)),
                            field_decl(12, StructuralFieldType::Scalar(i32_scalar)),
                        ],
                    ),
                    case_decl(
                        3,
                        102,
                        vec![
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
                    ),
                ],
            },
        ),
        packed_record_type(
            outer_id,
            vec![
                field_decl(20, StructuralFieldType::Scalar(u8_scalar)),
                field_decl(21, StructuralFieldType::Structural(inner_id)),
            ],
        ),
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let sum_layout = resolver.sum_layout(sum_id).unwrap();
    assert_eq!(sum_layout.discriminant, SumDiscriminantEncoding::Tagged);

    let mut fields_table = Vec::new();
    let mut cases_table = Vec::new();
    collect_sum_fields(
        &resolver,
        place_id(1),
        sum_id,
        &sum_layout,
        &mut fields_table,
        &mut cases_table,
    )
    .unwrap();
    collect_record_fields(&resolver, place_id(2), inner_id, &mut fields_table).unwrap();
    collect_record_fields(&resolver, place_id(3), outer_id, &mut fields_table).unwrap();
    fields_table.sort_unstable_by_key(|&(key, _)| key);
    cases_table.sort_unstable_by_key(|&(key, _)| key);

    let sum_words = (sum_layout.shape.byte_size as usize).div_ceil(8).max(1);
    let (inner_words, outer_words) = (2usize, 3usize);
    let total_words = sum_words + inner_words + outer_words + 6;
    let base_locals = [
        (1, 0),
        (2, sum_words),
        (3, sum_words + inner_words),
        (4, sum_words + inner_words + outer_words),
    ];
    let sum_selector = || {
        let mut instance = Selector {
            record_fields: fields_table.clone(),
            sum_cases: cases_table.clone(),
            ..selector()
        };
        instance.set_local_slots(&base_locals);
        instance
    };

    // 1. Tagged sum establish (case 2 with common u8 + signed i16/i32), membership, field read, and case terminator dispatch.
    let case2_initializers = vec![
        scalar_initializer(field_id(10), value_id(1)),
        scalar_initializer(field_id(11), value_id(2)),
        scalar_initializer(field_id(12), value_id(3)),
    ];
    #[rustfmt::skip]
    let sum_inputs = [
        (1, 0x7bu64), (2, (-321i64) as u64), (3, (-123_456i64) as u64), (4, 0), (5, 0), (6, 0),
    ];
    let mut membership_selector = sum_selector();
    membership_selector
        .establish_case(place_id(1), case_id(2), &case2_initializers, &sum_layout)
        .unwrap();
    // Check membership for case 2 (tag 1) -> 1, case 1 (tag 0) -> 0, and case payload read.
    for (tag, output) in [(1, value_id(4)), (0, value_id(5))] {
        membership_selector
            .case_membership(
                place_id(1),
                tag,
                sum_layout.tag_byte_offset,
                sum_layout.tag_shape.byte_size as u8,
                sum_layout.discriminant,
                output,
            )
            .unwrap();
    }
    membership_selector
        .read_local_field(place_id(1), Some(case_id(2)), field_id(11), value_id(6))
        .unwrap();
    assert_eval_raw_outputs(
        &membership_selector.code,
        &sum_inputs,
        total_words,
        &[(4, 1), (5, 0), (6, (-321i64) as u64)],
    );

    // StructuralCase terminator: dispatch tagged sum and deliver signed i16 + i32 payloads.
    let field11_offset = sum_layout.cases[1].fields[0].byte_offset;
    let field12_offset = sum_layout.cases[1].fields[1].byte_offset;
    let mut dispatch_selector = sum_selector();
    dispatch_selector
        .establish_case(place_id(1), case_id(2), &case2_initializers, &sum_layout)
        .unwrap();
    let case_successors = vec![
        case_branch(block_id(10), 0, vec![]),
        case_branch(
            block_id(11),
            1,
            vec![
                CasePayloadLoad {
                    field_byte_offset: field11_offset,
                    destination: value_id(4),
                    scalar_type: i16_closed,
                },
                CasePayloadLoad {
                    field_byte_offset: field12_offset,
                    destination: value_id(5),
                    scalar_type: i32_closed,
                },
            ],
        ),
    ];
    dispatch_selector
        .emit_case_dispatch(place_id(1), 0, &sum_layout, &case_successors)
        .unwrap();
    let exit_label = dispatch_selector.label();
    dispatch_selector.code.extend([
        Instruction::Label(Label::Block(dispatch_selector.machine, block_id(10))),
        Instruction::Imm(Value(value_id(6)), 999),
        Instruction::Jump(exit_label),
        Instruction::Label(Label::Block(dispatch_selector.machine, block_id(11))),
        Instruction::Mov(Value(value_id(6)), Value(value_id(4))),
        Instruction::Add(Value(value_id(6)), Value(value_id(5))),
        Instruction::Label(exit_label),
    ]);
    assert_eval_raw_outputs(
        &dispatch_selector.code,
        &sum_inputs,
        total_words,
        &[(6, ((-321i64) + (-123_456i64)) as u64)],
    );

    // Field stores put the case selector at the end of the container
    // path and carry the field ID separately. A whole-place copy has no
    // such field to consume the selector.
    let mut selected = sum_selector();
    selected.resolver = Some(StructuralLayoutResolver::new(&rows).unwrap());
    selected.set_place_type_ids(&[(1, sum_id), (2, inner_id)]);
    let payload_path = [StructuralPathSegment::Case(case_id(2))];
    selected
        .establish_case(place_id(1), case_id(2), &case2_initializers, &sum_layout)
        .unwrap();
    selected
        .store_projected_field(
            place_id(1),
            &payload_path,
            &[],
            field_id(11),
            value_id(1),
            field11_offset,
            2,
        )
        .unwrap();
    selected
        .read_local_field(place_id(1), Some(case_id(2)), field_id(11), value_id(4))
        .unwrap();
    selected
        .read_local_field(place_id(1), Some(case_id(2)), field_id(12), value_id(5))
        .unwrap();
    assert_eval_raw_outputs(
        &selected.code,
        &sum_inputs,
        total_words,
        &[(4, 0x7b), (5, (-123_456i64) as u64)],
    );

    selected.code.clear();
    selected
        .establish_case(
            place_id(1),
            case_id(3),
            &case2_initializers[..1],
            &sum_layout,
        )
        .unwrap();
    selected
        .establish_fields(
            place_id(2),
            None,
            &[
                scalar_initializer(field_id(1), value_id(1)),
                scalar_initializer(field_id(2), value_id(3)),
            ],
        )
        .unwrap();
    let case3_view = StructuralArgument {
        place: place_id(1),
        access: StructuralAccess::Owned,
        path: vec![StructuralPathSegment::Case(case_id(3))].into(),
    };
    selected.place_meta_mut(place_id(4)).byte_local =
        Some(LocalByteSequence::ViewSlot { writable: false });
    selected
        .establish_byte_sequence_literal(place_id(4), b"payload")
        .unwrap();
    selected
        .structural_byte_view_field_store(&case3_view, Some(field_id(14)), &[], place_id(4))
        .unwrap();

    let case3_offset = sum_layout.cases[2].fields[0].byte_offset;
    selected
        .store_projected_structural_field(
            place_id(1),
            &case3_view.path,
            &[],
            Some(field_id(13)),
            place_id(2),
            case3_offset,
            16,
        )
        .unwrap();
    selected
        .read_projected_field(
            place_id(1),
            &[
                StructuralPathSegment::Case(case_id(3)),
                StructuralPathSegment::Field(TerminalIdentityIndex(13)),
            ],
            None,
            field_id(2),
            value_id(4),
        )
        .unwrap();
    selected
        .structural_byte_sequence_field_length(&case3_view, Some(field_id(14)), &[], value_id(5))
        .unwrap();
    assert_eval_raw_outputs(
        &selected.code,
        &sum_inputs,
        total_words,
        &[(4, (-123_456i64) as u64), (5, 7)],
    );
    assert!(
        selected
            .resolve_local_path(
                place_id(1),
                &[
                    StructuralPathSegment::Case(case_id(2)),
                    StructuralPathSegment::Case(case_id(2)),
                    StructuralPathSegment::Field(TerminalIdentityIndex(11)),
                ],
                &[],
            )
            .is_err()
    );
    assert!(
        selected
            .store_projected_field(
                place_id(1),
                &payload_path,
                &[],
                field_id(11),
                value_id(1),
                field11_offset + 1,
                2,
            )
            .is_err()
    );
    assert!(
        selected
            .store_projected_field(
                place_id(1),
                &[StructuralPathSegment::Case(case_id(1))],
                &[],
                field_id(11),
                value_id(1),
                field11_offset,
                2,
            )
            .is_err()
    );
    assert!(
        selected
            .read_projected_field(
                place_id(1),
                &payload_path,
                Some(case_id(2)),
                field_id(11),
                value_id(4),
            )
            .is_err()
    );
    assert!(
        selected
            .resolve_local_path(place_id(1), &payload_path, &[])
            .is_err()
    );
    assert!(
        selected
            .store_projected_structural_field(
                place_id(1),
                &payload_path,
                &[],
                None,
                place_id(2),
                case3_offset,
                16,
            )
            .is_err()
    );

    // 2. ZeroSentinel sum: case 0 (all-zero) vs case 1 (nonzero u64 at offset 0).
    let zero_sentinel_layout = ConventionalSumLayout {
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
    for (active_case, initial_payload, expect_is_zero, expect_is_some, expect_dispatched) in [
        (case_id(1), vec![], 1u64, 0u64, 111u64),
        (
            case_id(2),
            vec![scalar_initializer(field_id(30), value_id(1))],
            0u64,
            1u64,
            0xfeed_face_cafe_1234u64,
        ),
    ] {
        let mut zero_sentinel_selector = selector();
        zero_sentinel_selector.set_local_slots(&[(1, 0)]);
        zero_sentinel_selector.sum_cases = vec![
            ((place_id(1), case_id(1)), 0),
            ((place_id(1), case_id(2)), 1),
        ];
        zero_sentinel_selector.record_fields = vec![(
            (place_id(1), Some(case_id(2)), field_id(30)),
            FieldLayout {
                offset: 0,
                byte_size: 8,
                scalar_type: Some(u64_closed),
            },
        )];
        zero_sentinel_selector
            .establish_case(
                place_id(1),
                active_case,
                &initial_payload,
                &zero_sentinel_layout,
            )
            .unwrap();
        for (tag, output) in [(0, value_id(2)), (1, value_id(3))] {
            zero_sentinel_selector
                .case_membership(
                    place_id(1),
                    tag,
                    0,
                    8,
                    SumDiscriminantEncoding::ZeroSentinel,
                    output,
                )
                .unwrap();
        }
        assert_eval_raw_outputs(
            &zero_sentinel_selector.code,
            &[(1, 0xfeed_face_cafe_1234), (2, 9), (3, 9)],
            2,
            &[(2, expect_is_zero), (3, expect_is_some)],
        );

        let mut dispatch_zero_sentinel = Selector {
            places: zero_sentinel_selector.places.clone(),
            sum_cases: zero_sentinel_selector.sum_cases.clone(),
            record_fields: zero_sentinel_selector.record_fields.clone(),
            ..selector()
        };
        dispatch_zero_sentinel
            .establish_case(
                place_id(1),
                active_case,
                &initial_payload,
                &zero_sentinel_layout,
            )
            .unwrap();
        let zero_sentinel_branches = vec![
            case_branch(block_id(20), 0, vec![]),
            case_branch(
                block_id(21),
                1,
                vec![CasePayloadLoad {
                    field_byte_offset: 0,
                    destination: value_id(2),
                    scalar_type: u64_closed,
                }],
            ),
        ];
        dispatch_zero_sentinel
            .emit_case_dispatch(
                place_id(1),
                0,
                &zero_sentinel_layout,
                &zero_sentinel_branches,
            )
            .unwrap();
        let done = dispatch_zero_sentinel.label();
        dispatch_zero_sentinel.code.extend([
            Instruction::Label(Label::Block(dispatch_zero_sentinel.machine, block_id(20))),
            Instruction::Imm(Value(value_id(3)), 111),
            Instruction::Jump(done),
            Instruction::Label(Label::Block(dispatch_zero_sentinel.machine, block_id(21))),
            Instruction::Mov(Value(value_id(3)), Value(value_id(2))),
            Instruction::Label(done),
        ]);
        assert_eval_raw_outputs(
            &dispatch_zero_sentinel.code,
            &[(1, 0xfeed_face_cafe_1234), (2, 0)],
            2,
            &[(3, expect_dispatched)],
        );
    }

    // 3. Nested structural field init + StoreStructuralField + unrolled & looped byte copies.
    let mut copy_selector = sum_selector();
    // Establish inner record place_id(2) = { f1 = 0x1122334455667788, f2 = -777 }
    copy_selector
        .establish_fields(
            place_id(2),
            None,
            &[
                scalar_initializer(field_id(1), value_id(1)),
                scalar_initializer(field_id(2), value_id(2)),
            ],
        )
        .unwrap();
    // Establish outer record place_id(3) = { f20 = 0x55, f21 = Structural(place_id(2)) }, then copy whole place_id(3) -> place_id(4) (24 bytes),
    // and test looped copy (> 32 bytes: 45 bytes) from place_id(3) -> place_id(4).
    copy_selector
        .establish_fields(
            place_id(3),
            None,
            &[
                scalar_initializer(field_id(20), value_id(3)),
                RecordFieldInitializer {
                    field: field_id(21),
                    value: RecordFieldValue::Structural(owned_structural_arg(place_id(2))),
                },
            ],
        )
        .unwrap();
    copy_selector
        .store_local_structural_field(place_id(4), None, place_id(3), 0, 24)
        .unwrap();
    // Read nested inner.f2 from place_id(4) at offset 8 (f21) + 8 (f2) = 16.
    copy_selector.local_address(place_id(4)).unwrap();
    copy_selector.code.extend([
        Instruction::Imm(RIGHT_SCRATCH, 16),
        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
    ]);
    copy_selector
        .load_le_bytes(value_id(4), 4, i32_closed)
        .unwrap();
    assert_eval_raw_outputs(
        &copy_selector.code,
        &[(1, 0x1122_3344_5566_7788), (2, (-777i64) as u64), (3, 0x55)],
        total_words,
        &[(4, (-777i64) as u64)],
    );

    // Exercise both sides of the unroll threshold and a partial final
    // word. The last copied byte and the following sentinel must survive.
    for size in [16u32, 24, 40, 45, 47] {
        let mut size_selector = selector();
        size_selector.set_local_slots(&[(1, 0), (2, 6)]);
        for (place, offset, byte) in [(place_id(1), size - 1, 0xab), (place_id(2), size, 0xcd)] {
            size_selector.local_address(place).unwrap();
            size_selector.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, u64::from(offset)),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                Instruction::Imm(AUXILIARY, byte),
                Instruction::StoreByte(SCRATCH, AUXILIARY),
            ]);
        }
        size_selector
            .copy_local_bytes(place_id(2), 0, place_id(1), 0, size)
            .unwrap();
        size_selector.local_address(place_id(2)).unwrap();
        size_selector.code.extend([
            Instruction::Imm(RIGHT_SCRATCH, u64::from(size - 1)),
            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            Instruction::LoadByte(Value(value_id(1)), SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
            Instruction::LoadByte(RIGHT_SCRATCH, SCRATCH),
            Instruction::Add(Value(value_id(1)), RIGHT_SCRATCH),
        ]);
        assert_eq!(
            eval_selected_with_locals(&size_selector.code, &[], value_id(1), 12).unwrap(),
            0xab + 0xcd,
            "copy of {size} bytes"
        );
    }

    // Fail-closed controls: non-zero whole-local store offset, field store geometry mismatch, invalid ZeroSentinel tag.
    assert!(
        copy_selector
            .store_local_structural_field(place_id(4), None, place_id(3), 8, 24)
            .is_err()
    );
    assert!(
        copy_selector
            .store_local_structural_field(place_id(3), Some(field_id(21)), place_id(2), 0, 16)
            .is_err()
    );
    assert!(
        copy_selector
            .case_membership(
                place_id(1),
                2,
                0,
                8,
                SumDiscriminantEncoding::ZeroSentinel,
                value_id(4)
            )
            .is_err()
    );
    assert!(
        copy_selector
            .case_membership(
                place_id(1),
                0,
                0,
                3,
                SumDiscriminantEncoding::Tagged,
                value_id(4)
            )
            .is_err()
    );
}

#[test]
fn write_subslice_concat_equal_and_predicates_execute_on_alpha_vm() {
    let (u8_closed, i32_closed) = (closed_unsigned(8), closed_signed(32));

    // 1. HostedWriteByteI32 emits opcode 0x12 WRITE bytes to Alpha stdout.
    let mut write_selector = selector();
    write_selector.set_value_type_ids(&[(1, i32_closed), (2, i32_closed), (3, i32_closed)]);
    for operand in [value_id(1), value_id(2), value_id(3)] {
        write_selector
            .hosted_write_byte_i32(false, operand)
            .unwrap();
    }
    let (returned, output) = eval_selected_with_locals_and_output(
        &write_selector.code,
        &[
            (value_id(1), u64::from(b'O')),
            (value_id(2), u64::from(b'K')),
            (value_id(3), u64::from(b'\n')),
        ],
        value_id(1),
        0,
    )
    .unwrap();
    assert_eq!(returned, u64::from(b'O'));
    assert_eq!(output, b"OK\n");
    // Fail-closed: non-unit result or non-i32 source.
    assert!(
        write_selector
            .hosted_write_byte_i32(true, value_id(1))
            .is_err()
    );
    write_selector.set_value_type_ids(&[(4, u8_closed)]);
    assert!(
        write_selector
            .hosted_write_byte_i32(false, value_id(4))
            .is_err()
    );

    // 2. Subslice (read-only + writable views), concatenation, and byte equality.
    // 1: "Hello, "; 2: "xxAlpha!yy"; 3: subslice 2[2..8]; 4: BoundedOwned(24) concat 1+3;
    // 5: "Hello, Alpha!"; 6: "Hello, Alpha?"; 7: writable subslice 4[7..13].
    let mut byte_selector = selector();
    byte_selector.set_local_slots(&[(1, 0), (2, 3), (3, 7), (4, 9), (5, 13), (6, 17), (7, 21)]);
    let ro_view = LocalByteSequence::ViewSlot { writable: false };
    byte_selector.set_byte_locals([
        (place_id(1), ro_view),
        (place_id(2), ro_view),
        (place_id(3), ro_view),
        (
            place_id(4),
            LocalByteSequence::BoundedOwned { capacity: 24 },
        ),
        (place_id(5), ro_view),
        (place_id(6), ro_view),
        (place_id(7), LocalByteSequence::ViewSlot { writable: true }),
    ]);
    byte_selector.set_value_type_ids(&[(10, u8_closed)]);

    for (place, bytes) in [
        (1, b"Hello, ".as_slice()),
        (2, b"xxAlpha!yy"),
        (5, b"Hello, Alpha!"),
        (6, b"Hello, Alpha?"),
    ] {
        byte_selector
            .establish_byte_sequence_literal(place_id(place), bytes)
            .unwrap();
    }
    byte_selector
        .byte_sequence_subslice(place_id(3), place_id(2), value_id(1), value_id(2))
        .unwrap();
    byte_selector
        .byte_sequence_length(place_id(1), 8, value_id(3))
        .unwrap();
    byte_selector
        .byte_sequence_length(place_id(3), 8, value_id(4))
        .unwrap();
    byte_selector
        .byte_sequence_concat(
            place_id(4),
            &whole_byte_operand(place_id(1), value_id(3)),
            &whole_byte_operand(place_id(3), value_id(4)),
        )
        .unwrap();
    byte_selector
        .byte_sequence_length(place_id(4), 0, value_id(5))
        .unwrap();
    byte_selector
        .byte_sequence_length(place_id(5), 8, value_id(6))
        .unwrap();
    byte_selector
        .byte_sequence_equal(
            &whole_byte_operand(place_id(4), value_id(5)),
            &whole_byte_operand(place_id(5), value_id(6)),
            value_id(7),
        )
        .unwrap();
    byte_selector
        .byte_sequence_equal(
            &whole_byte_operand(place_id(4), value_id(5)),
            &whole_byte_operand(place_id(6), value_id(6)),
            value_id(8),
        )
        .unwrap();
    // Mutate place_id(4)[12] from '!' to '?' through writable subslice place_id(7) = place_id(4)[7..13], index 5.
    byte_selector
        .byte_sequence_subslice(place_id(7), place_id(4), value_id(3), value_id(5))
        .unwrap();
    byte_selector
        .byte_sequence_write(place_id(7), value_id(9), value_id(10))
        .unwrap();
    byte_selector
        .byte_sequence_equal(
            &whole_byte_operand(place_id(4), value_id(5)),
            &whole_byte_operand(place_id(6), value_id(6)),
            value_id(11),
        )
        .unwrap();

    // Before mutation: place_id(4) == "Hello, Alpha!" (value_id(7) == 1), != "Hello, Alpha?" (value_id(8) == 0).
    // After mutation through writable subslice: place_id(4) == "Hello, Alpha?" (value_id(11) == 1)!
    #[rustfmt::skip]
    assert_eval_raw_outputs(
        &byte_selector.code,
        &[
            (1, 2), (2, 8), (3, 0), (4, 0), (5, 0), (6, 0),
            (7, 9), (8, 9), (9, 5), (10, u64::from(b'?')), (11, 9),
        ],
        23,
        &[(7, 1), (8, 0), (11, 1)],
    );
    // Fail-closed: cannot write through read-only ViewSlot place_id(3) or escalate shared->mutable subslice.
    assert!(
        byte_selector
            .byte_sequence_write(place_id(3), value_id(9), value_id(10))
            .is_err()
    );
    assert!(
        byte_selector
            .byte_sequence_subslice(place_id(7), place_id(3), value_id(1), value_id(2))
            .is_err()
    );

    // 3. All 4 ByteSequencePredicates: NonEmpty, NoNul, AsciiOnly, and exhaustive RFC 3629 ValidUtf8.
    #[rustfmt::skip]
    let predicate_samples: &[&[u8]] = &[
        b"", b"hello", b"a\0b", b"\x7f", b"\x80", b"\xbf",
        // Valid 2-, 3-, 4-byte UTF-8 boundary codepoints
        "\u{0080}".as_bytes(), "\u{07ff}".as_bytes(), "\u{0800}".as_bytes(), "\u{d7ff}".as_bytes(),
        "\u{e000}".as_bytes(), "\u{ffff}".as_bytes(), "\u{10000}".as_bytes(), "\u{10ffff}".as_bytes(),
        "a\u{00e9}\u{2603}\u{1f600}z".as_bytes(),
        // Overlong encodings (must reject)
        &[0xc0, 0x80], &[0xc1, 0xbf], &[0xe0, 0x80, 0x80], &[0xe0, 0x9f, 0xbf],
        &[0xf0, 0x80, 0x80, 0x80], &[0xf0, 0x8f, 0xbf, 0xbf],
        // UTF-16 surrogates U+D800..U+DFFF & out-of-range > U+10FFFF (must reject)
        &[0xed, 0xa0, 0x80], &[0xed, 0xbf, 0xbf], &[0xf4, 0x90, 0x80, 0x80], &[0xf5, 0x80, 0x80, 0x80],
        // Truncated multi-byte sequences (must reject)
        &[0xc2], &[0xe2, 0x82], &[0xf0, 0x9f, 0x98],
    ];
    for &sample in predicate_samples {
        for predicate in ByteSequencePredicate::ALL {
            let mut predicate_selector = selector();
            predicate_selector.set_local_slots(&[(1, 0)]);
            predicate_selector.set_byte_locals([(place_id(1), ro_view)]);
            predicate_selector
                .establish_byte_sequence_literal(place_id(1), sample)
                .unwrap();
            predicate_selector
                .byte_sequence_length(place_id(1), 8, value_id(1))
                .unwrap();
            predicate_selector
                .byte_sequence_predicate(
                    &whole_byte_operand(place_id(1), value_id(1)),
                    predicate,
                    value_id(2),
                )
                .unwrap();
            let actual = eval_selected_with_locals(
                &predicate_selector.code,
                &[(value_id(1), 0)],
                value_id(2),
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
    use terminal_psi::{StructuralAccess, StructuralFieldType};

    let (i32_scalar, u64_scalar) = (signed_scalar(32), unsigned_scalar(64));
    let (i32_closed, u64_closed) = (closed_signed(32), closed_unsigned(64));
    let (element_id, array_id, mutable_view_id, shared_view_id, record_id, structural_array_id) = (
        type_id(1),
        type_id(2),
        type_id(3),
        type_id(4),
        type_id(5),
        type_id(6),
    );

    let rows = vec![
        primitive_scalar_type(element_id, i32_scalar),
        fixed_array_type(array_id, element_id, 4),
        element_view_type(mutable_view_id, element_id, StructuralAccess::MutableBorrow),
        element_view_type(shared_view_id, element_id, StructuralAccess::SharedBorrow),
        packed_record_type(
            record_id,
            vec![
                relevant_field(field_id(10), 10, StructuralFieldType::Scalar(u64_scalar)),
                relevant_field(field_id(11), 11, StructuralFieldType::Scalar(i32_scalar)),
            ],
        ),
        fixed_array_type(structural_array_id, record_id, 2),
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let layouts = StructuralLayouts::new(&rows).unwrap();
    let array_storage = layouts.scalar_array_storage(array_id).unwrap();
    let mutable_view = resolve_local_element_view(&resolver, mutable_view_id).unwrap();
    let shared_view = resolve_local_element_view(&resolver, shared_view_id).unwrap();
    let structural_array_layout =
        resolve_structural_array_layout(&resolver, structural_array_id).unwrap();
    assert_eq!(mutable_view.stride, 4);
    assert_eq!(mutable_view.element_width, Some(4));
    assert!(mutable_view.writable);
    assert!(!shared_view.writable);
    assert_eq!(structural_array_layout.stride, 16);
    assert_eq!(structural_array_layout.element_byte_size, 16);
    assert_eq!(structural_array_layout.length, 2);

    // 1. FixedArray -> Mutable ElementView -> Subslice [1..4] -> Write index 1 (backing index 2) -> Read back via backing array and subslice.
    let mut view_selector = selector();
    view_selector.set_local_slots(&[(1, 0), (2, 2), (3, 4), (4, 6)]);
    view_selector.set_array_locals([(place_id(1), array_storage)]);
    view_selector.set_element_views([
        (place_id(2), mutable_view),
        (place_id(3), mutable_view),
        (place_id(4), shared_view),
    ]);
    view_selector.set_value_type_ids(&[(7, i32_closed)]);

    view_selector
        .establish_scalar_array(
            place_id(1),
            &[value_id(1), value_id(2), value_id(3), value_id(4)],
            array_storage,
        )
        .unwrap();
    view_selector
        .element_view_fixed_array(place_id(2), place_id(1), value_id(5))
        .unwrap();
    view_selector
        .element_view_subslice(place_id(3), place_id(2), value_id(6), value_id(5))
        .unwrap();
    view_selector
        .element_view_length(place_id(3), 8, value_id(8))
        .unwrap();
    view_selector
        .element_view_write(place_id(3), value_id(6), value_id(7))
        .unwrap();
    view_selector
        .element_view_read(place_id(3), value_id(6), i32_closed, value_id(9))
        .unwrap();
    view_selector
        .read_local_scalar_array(
            place_id(1),
            &[StructuralPathSegment::FixedIndex(2)],
            &[],
            value_id(10),
        )
        .unwrap();

    // Subslice [1..4] has length 3, element [1] == backing [2] == -777.
    #[rustfmt::skip]
    assert_eval_raw_outputs(
        &view_selector.code,
        &[
            (1, 10), (2, (-20i64) as u64), (3, 30), (4, (-40i64) as u64),
            (5, 4), (6, 1), (7, (-777i64) as u64), (8, 0), (9, 0), (10, 0),
        ],
        10,
        &[(8, 3), (9, (-777i64) as u64), (10, (-777i64) as u64)],
    );

    // Fail-closed controls: write to shared view, escalate shared->mutable subslice, wrong length offset, scalar mismatch.
    assert!(
        view_selector
            .element_view_write(place_id(4), value_id(6), value_id(7))
            .is_err()
    );
    assert!(
        view_selector
            .element_view_subslice(place_id(3), place_id(4), value_id(6), value_id(5))
            .is_err()
    );
    assert!(
        view_selector
            .element_view_length(place_id(3), 0, value_id(8))
            .is_err()
    );
    assert!(
        view_selector
            .element_view_read(place_id(3), value_id(6), u64_closed, value_id(9))
            .is_err()
    );

    // 2. EstablishStructuralArray of 2 records + EstablishReference verifying stored address matches target.
    let mut record_fields = Vec::new();
    for place in [place_id(1), place_id(2)] {
        collect_record_fields(&resolver, place, record_id, &mut record_fields).unwrap();
    }
    record_fields.sort_unstable_by_key(|&(key, _)| key);

    let mut array_selector = Selector {
        record_fields,
        ..selector()
    };
    array_selector.set_local_slots(&[(1, 0), (2, 2), (3, 4), (4, 8)]);
    array_selector.set_structural_arrays([(place_id(3), structural_array_layout)]);
    for (place, first, second) in [(place_id(1), 1, 2), (place_id(2), 3, 4)] {
        array_selector
            .establish_fields(
                place,
                None,
                &[
                    scalar_initializer(field_id(10), value_id(first)),
                    scalar_initializer(field_id(11), value_id(second)),
                ],
            )
            .unwrap();
    }
    array_selector
        .establish_structural_array(
            place_id(3),
            &[
                owned_structural_arg(place_id(1)),
                owned_structural_arg(place_id(2)),
            ],
            32,
        )
        .unwrap();
    // EstablishReference place_id(4) -> &place_id(3), deref place_id(4) + 24 (element 1, field 11 @ offset 8).
    array_selector
        .establish_reference(place_id(4), place_id(3), &[], &[], false)
        .unwrap();
    array_selector.local_address(place_id(4)).unwrap();
    array_selector.code.extend([
        Instruction::Load(SCRATCH, SCRATCH),
        Instruction::Imm(RIGHT_SCRATCH, 24),
        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
    ]);
    array_selector
        .load_le_bytes(value_id(5), 4, i32_closed)
        .unwrap();
    assert_eval_raw_outputs(
        &array_selector.code,
        &[
            (1, 100),
            (2, (-11i64) as u64),
            (3, 200),
            (4, (-999i64) as u64),
        ],
        10,
        &[(5, (-999i64) as u64)],
    );
    // Fail-closed: wrong structural array element count.
    assert!(
        array_selector
            .establish_structural_array(place_id(3), &[owned_structural_arg(place_id(1))], 32)
            .is_err()
    );
}

#[test]
fn projected_paths_and_establish_element_view_execute_on_alpha_vm() {
    use terminal_psi::{
        ByteSequenceCarrier, ElementViewRegion, StructuralAccess, StructuralFieldType,
        StructuralPathSegment, StructuralTypeShape, TerminalIdentityIndex,
    };

    let (u8_scalar, u16_scalar, i32_scalar, u64_scalar) = (
        unsigned_scalar(8),
        unsigned_scalar(16),
        signed_scalar(32),
        unsigned_scalar(64),
    );
    let (u8_closed, u16_closed, u64_closed) =
        (closed_unsigned(8), closed_unsigned(16), closed_unsigned(64));
    let (u8_ty, u16_ty, array_u16_ty, view_u16_shared, view_u16_mut) =
        (type_id(1), type_id(2), type_id(3), type_id(4), type_id(5));
    let (view_u8_shared, record_type, record_array_type, record_array_reference_type) =
        (type_id(6), type_id(7), type_id(8), type_id(9));

    let rows = vec![
        primitive_scalar_type(u8_ty, u8_scalar),
        primitive_scalar_type(u16_ty, u16_scalar),
        fixed_array_type(array_u16_ty, u16_ty, 4),
        element_view_type(view_u16_shared, u16_ty, StructuralAccess::SharedBorrow),
        element_view_type(view_u16_mut, u16_ty, StructuralAccess::MutableBorrow),
        structural_type(
            view_u8_shared,
            6,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }),
        ),
        packed_record_type(
            record_type,
            vec![
                relevant_field(field_id(10), 10, StructuralFieldType::Scalar(u64_scalar)),
                relevant_field(field_id(11), 11, StructuralFieldType::Scalar(i32_scalar)),
            ],
        ),
        fixed_array_type(record_array_type, record_type, 2),
        reference_type(
            record_array_reference_type,
            record_array_type,
            StructuralAccess::SharedBorrow,
        ),
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let layouts = StructuralLayouts::new(&rows).unwrap();
    let array_storage = layouts.scalar_array_storage(array_u16_ty).unwrap();
    let structural_array_layout =
        resolve_structural_array_layout(&resolver, record_array_type).unwrap();
    let view_shared_layout = resolve_local_element_view(&resolver, view_u16_shared).unwrap();
    let view_mut_layout = resolve_local_element_view(&resolver, view_u16_mut).unwrap();

    // 1. EstablishElementView(WholeCollection) on FixedArray[u16; 4] + EstablishElementView(WholeRepresentation) to u8 view.
    let mut instruction_selector = selector_with_resolver(&rows);
    instruction_selector.set_local_slots(&[(1, 0), (2, 1), (3, 3), (4, 5)]);
    instruction_selector.set_place_type_ids(&[
        (1, array_u16_ty),
        (2, view_u16_shared),
        (3, view_u16_mut),
        (4, view_u8_shared),
    ]);
    instruction_selector.set_array_locals([(place_id(1), array_storage)]);
    instruction_selector.set_element_views([
        (place_id(2), view_shared_layout),
        (place_id(3), view_mut_layout),
    ]);
    instruction_selector
        .set_byte_locals([(place_id(4), LocalByteSequence::ViewSlot { writable: false })]);
    instruction_selector.set_value_type_ids(&[(5, u64_closed)]);
    instruction_selector
        .establish_scalar_array(
            place_id(1),
            &[value_id(1), value_id(2), value_id(3), value_id(4)],
            array_storage,
        )
        .unwrap();
    instruction_selector
        .establish_element_view(
            place_id(2),
            view_u16_shared,
            place_id(2),
            &shared_structural_arg(place_id(1)),
            u16_ty,
            ElementViewRegion::WholeCollection,
            &[],
        )
        .unwrap();
    instruction_selector
        .element_view_read(place_id(2), value_id(5), u16_closed, value_id(6))
        .unwrap();
    instruction_selector
        .establish_element_view(
            place_id(4),
            view_u8_shared,
            place_id(4),
            &shared_structural_arg(place_id(1)),
            u8_ty,
            ElementViewRegion::WholeRepresentation {
                source_length: value_id(7),
                obligation: obligation_id(1),
            },
            &[],
        )
        .unwrap();
    instruction_selector
        .byte_sequence_length(place_id(4), 8, value_id(8))
        .unwrap();
    instruction_selector
        .byte_sequence_read(place_id(4), value_id(9), u8_closed, value_id(10))
        .unwrap();
    // Element 2 is 0x5566 little-endian -> byte 4 = 0x66, byte 5 = 0x55.
    #[rustfmt::skip]
    assert_eval_raw_outputs(
        &instruction_selector.code,
        &[
            (1, 0x1122), (2, 0x3344), (3, 0x5566), (4, 0x7788),
            (5, 2), (6, 0), (7, 4), (8, 0), (9, 5), (10, 0),
        ],
        7,
        &[(6, 0x5566), (8, 8), (10, 0x55)],
    );
    // Fail-closed: cannot derive mutable view place_id(3) from shared view place_id(2).
    assert!(
        instruction_selector
            .establish_element_view(
                place_id(3),
                view_u16_mut,
                place_id(3),
                &shared_structural_arg(place_id(2)),
                u16_ty,
                ElementViewRegion::WholeCollection,
                &[],
            )
            .is_err()
    );

    let populate_record_array = |target_selector: &mut Selector<'_>| {
        for (place, first, second) in [(place_id(1), 1, 2), (place_id(2), 3, 4)] {
            target_selector
                .establish_fields(
                    place,
                    None,
                    &[
                        scalar_initializer(field_id(10), value_id(first)),
                        scalar_initializer(field_id(11), value_id(second)),
                    ],
                )
                .unwrap();
        }
        target_selector
            .establish_structural_array(
                place_id(3),
                &[
                    owned_structural_arg(place_id(1)),
                    owned_structural_arg(place_id(2)),
                ],
                32,
            )
            .unwrap();
    };

    // 2. Projected path through Referent -> FixedIndex(1) -> Field(11) on [Rec; 2] + canonical literal leaf copy.
    let mut record_fields = Vec::new();
    for place in [place_id(1), place_id(2)] {
        collect_record_fields(&resolver, place, record_type, &mut record_fields).unwrap();
    }
    record_fields.sort_unstable_by_key(|&(key, _)| key);
    let mut projected_selector = Selector {
        record_fields: record_fields.clone(),
        ..selector_with_resolver(&rows)
    };
    projected_selector.set_local_slots(&[(1, 0), (2, 2), (3, 4), (4, 8), (5, 9), (6, 13)]);
    projected_selector.set_place_type_ids(&[
        (1, record_type),
        (2, record_type),
        (3, record_array_type),
        (4, record_array_reference_type),
        (5, view_u8_shared),
        (6, view_u8_shared),
    ]);
    projected_selector.set_structural_arrays([(place_id(3), structural_array_layout)]);
    projected_selector.set_byte_locals([
        (place_id(5), LocalByteSequence::ViewSlot { writable: false }),
        (place_id(6), LocalByteSequence::ViewSlot { writable: false }),
    ]);
    populate_record_array(&mut projected_selector);
    projected_selector
        .establish_reference(place_id(4), place_id(3), &[], &[], false)
        .unwrap();
    projected_selector
        .read_local_projected_scalar(
            place_id(4),
            &[
                StructuralPathSegment::Referent,
                StructuralPathSegment::FixedIndex(1),
                StructuralPathSegment::Field(TerminalIdentityIndex(11)),
            ],
            &[],
            i32_scalar,
            value_id(5),
        )
        .unwrap();
    // Canonical byte literal place_id(5) copied via 16-byte copy_local_bytes into place_id(6) preserves (ptr, len)!
    projected_selector
        .establish_byte_sequence_literal(place_id(5), b"Alpha")
        .unwrap();
    projected_selector
        .copy_local_bytes(place_id(6), 0, place_id(5), 0, 16)
        .unwrap();
    projected_selector
        .byte_sequence_read(place_id(6), value_id(6), u8_closed, value_id(7))
        .unwrap();
    #[rustfmt::skip]
    let projected_inputs = [
        (1, 10), (2, (-1i64) as u64), (3, 20), (4, (-42i64) as u64), (5, 0), (6, 4), (7, 0),
    ];
    assert_eval_raw_outputs(
        &projected_selector.code,
        &projected_inputs,
        16,
        &[(5, (-42i64) as u64), (7, u64::from(b'a'))],
    );

    // 3. Structural ElementView (@[Rec]) accessed through a borrowed param pointer + FixedIndex(1).Field(11).
    let (view_rec_shared, view_rec_mut) = (type_id(10), type_id(11));
    drop(instruction_selector);
    drop(projected_selector);
    drop(resolver);
    let mut rows_with_rec_view = rows;
    rows_with_rec_view.push(element_view_type(
        view_rec_shared,
        record_type,
        StructuralAccess::SharedBorrow,
    ));
    rows_with_rec_view.push(element_view_type(
        view_rec_mut,
        record_type,
        StructuralAccess::MutableBorrow,
    ));
    let view_resolver = StructuralLayoutResolver::new(&rows_with_rec_view).unwrap();
    let rec_view_shared_layout =
        resolve_local_element_view(&view_resolver, view_rec_shared).unwrap();
    let rec_view_mut_layout = resolve_local_element_view(&view_resolver, view_rec_mut).unwrap();
    let mut parameter_selector = Selector {
        resolver: Some(view_resolver),
        record_fields,
        ..selector()
    };
    parameter_selector.set_local_slots(&[(1, 0), (2, 2), (3, 4), (4, 8), (5, 10), (6, 11)]);
    parameter_selector.set_param_pointers([place_id(5)]);
    parameter_selector.set_readonly_param_places([place_id(5)]);
    parameter_selector.set_place_type_ids(&[
        (1, record_type),
        (2, record_type),
        (3, record_array_type),
        (4, view_rec_shared),
        (5, view_rec_shared),
        (6, view_rec_mut),
    ]);
    parameter_selector.set_structural_arrays([(place_id(3), structural_array_layout)]);
    parameter_selector.set_element_views([
        (place_id(4), rec_view_shared_layout),
        (place_id(5), rec_view_shared_layout),
        (place_id(6), rec_view_mut_layout),
    ]);
    populate_record_array(&mut parameter_selector);
    parameter_selector
        .establish_element_view(
            place_id(4),
            view_rec_shared,
            place_id(4),
            &shared_structural_arg(place_id(3)),
            record_type,
            ElementViewRegion::WholeCollection,
            &[],
        )
        .unwrap();
    parameter_selector.local_address(place_id(4)).unwrap();
    parameter_selector
        .code
        .push(Instruction::Mov(TEMP1, SCRATCH));
    parameter_selector
        .raw_local_slot_address(place_id(5))
        .unwrap();
    parameter_selector
        .code
        .push(Instruction::Store(SCRATCH, TEMP1));
    assert!(
        parameter_selector
            .establish_element_view(
                place_id(6),
                view_rec_mut,
                place_id(6),
                &shared_structural_arg(place_id(5)),
                record_type,
                ElementViewRegion::WholeCollection,
                &[],
            )
            .is_err()
    );
    parameter_selector
        .element_view_length(place_id(5), 8, value_id(6))
        .unwrap();
    parameter_selector
        .read_local_projected_scalar(
            place_id(5),
            &[
                StructuralPathSegment::FixedIndex(1),
                StructuralPathSegment::Field(TerminalIdentityIndex(11)),
            ],
            &[],
            i32_scalar,
            value_id(5),
        )
        .unwrap();
    assert_eval_raw_outputs(
        &parameter_selector.code,
        &projected_inputs,
        14,
        &[(6, 2), (5, (-42i64) as u64)],
    );
}

#[test]
fn structural_block_bindings_swap_and_escalation_execute_on_alpha_vm() {
    use terminal_psi::{StructuralAccess, StructuralFieldType};

    let u64_scalar = unsigned_scalar(64);
    let record_type = type_id(1);
    let rows = vec![no_cleanup(packed_record_type(
        record_type,
        vec![
            relevant_field(field_id(1), 10, StructuralFieldType::Scalar(u64_scalar)),
            relevant_field(field_id(2), 11, StructuralFieldType::Scalar(u64_scalar)),
        ],
    ))];
    let binding =
        |parameter: PlaceId, place: PlaceId, access: StructuralAccess| LegalizedStructuralBinding {
            semantic: abstract_operations::AbstractStructuralBinding {
                parameter,
                argument: structural_argument(place, access),
            },
            indices: vec![].into(),
        };
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let mut record_fields = Vec::new();
    for place in [place_id(1), place_id(2), place_id(3), place_id(4)] {
        collect_record_fields(&resolver, place, record_type, &mut record_fields).unwrap();
    }
    record_fields.sort_unstable_by_key(|&(key, _)| key);

    let mut instruction_selector = Selector {
        resolver: Some(resolver),
        owned_binding_scratch_base: 7,
        owned_binding_scratch_words: 4,
        record_fields,
        ..selector()
    };
    instruction_selector.set_local_slots(&[(1, 0), (2, 2), (3, 4), (4, 5), (5, 6)]);
    instruction_selector.set_param_pointers([place_id(3), place_id(4), place_id(5)]);
    instruction_selector.set_readonly_param_places([place_id(3)]);
    let borrowed = |access| BlockParamKind::Borrowed {
        access,
        structural_type: record_type,
    };
    instruction_selector.set_block_structural_params([
        (place_id(1), BlockParamKind::Owned { byte_size: 16 }),
        (place_id(2), BlockParamKind::Owned { byte_size: 16 }),
        (place_id(3), borrowed(StructuralAccess::SharedBorrow)),
        (place_id(4), borrowed(StructuralAccess::SharedBorrow)),
        (place_id(5), borrowed(StructuralAccess::MutableBorrow)),
    ]);
    instruction_selector.set_place_type_ids(&[
        (1, record_type),
        (2, record_type),
        (3, record_type),
        (4, record_type),
        (5, record_type),
    ]);

    // Fail-closed: cannot bind shared-borrow place place_id(3) to mutable block parameter place_id(5).
    assert!(
        instruction_selector
            .emit_structural_bindings(
                &[binding(
                    place_id(5),
                    place_id(3),
                    StructuralAccess::SharedBorrow
                )],
                0,
            )
            .is_err()
    );

    // Initialize place_id(1) = {11, 22}, place_id(2) = {33, 44}, bind place_id(3) -> place_id(1), place_id(4) -> place_id(2).
    for (place, first, second) in [(place_id(1), 1, 2), (place_id(2), 3, 4)] {
        instruction_selector
            .establish_fields(
                place,
                None,
                &[
                    scalar_initializer(field_id(1), value_id(first)),
                    scalar_initializer(field_id(2), value_id(second)),
                ],
            )
            .unwrap();
    }
    instruction_selector
        .emit_structural_bindings(
            &[
                binding(place_id(3), place_id(1), StructuralAccess::SharedBorrow),
                binding(place_id(4), place_id(2), StructuralAccess::SharedBorrow),
            ],
            0,
        )
        .unwrap();
    // Simultaneous swap of owned place_id(1) <-> place_id(2) AND borrowed pointers place_id(3) <-> place_id(4)!
    // After swap: place_id(1) = {33, 44}, place_id(2) = {11, 22}, place_id(3) points to place_id(2) ({11, 22}), place_id(4) points to place_id(1) ({33, 44}).
    instruction_selector
        .emit_structural_bindings(
            &[
                binding(place_id(1), place_id(2), StructuralAccess::Owned),
                binding(place_id(2), place_id(1), StructuralAccess::Owned),
                binding(place_id(3), place_id(4), StructuralAccess::SharedBorrow),
                binding(place_id(4), place_id(3), StructuralAccess::SharedBorrow),
            ],
            0,
        )
        .unwrap();
    for (place, field, output) in [(1, 1, 5), (2, 2, 6), (3, 1, 7), (4, 2, 8)] {
        instruction_selector
            .read_local_field(place_id(place), None, field_id(field), value_id(output))
            .unwrap();
    }
    #[rustfmt::skip]
    assert_eval_raw_outputs(
        &instruction_selector.code,
        &[(1, 11), (2, 22), (3, 33), (4, 44), (5, 0), (6, 0), (7, 0), (8, 0)],
        12,
        &[(5, 33), (6, 22), (7, 11), (8, 44)],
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
    let mut wide_parameters = vec![ValueShape::integer(8, 8); 8];
    wide_parameters.extend([
        ValueShape::integer(5, 1),
        ValueShape::integer(24, 8),
        ValueShape::borrowed_reference(16, 8),
    ]);
    let wide_plan = evaluate_call_plan(
        CallingPolicy::Alpha,
        &CallSignature {
            parameters: wide_parameters,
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
    for width in 0u32..=8 {
        let mut selector_instance = selector();
        selector_instance.code.extend([
            Instruction::LocalAddress(0),
            Instruction::Imm(TEMP1, 0x8877_6655_4433_2211),
            Instruction::Store(SCRATCH, TEMP1),
            Instruction::LocalAddress(0),
        ]);
        selector_instance
            .load_packed_bytes_to(RESULT, width)
            .unwrap();
        selector_instance
            .code
            .push(Instruction::Mov(Value(value_id(1)), RESULT));
        let expected = if width == 8 {
            0x8877_6655_4433_2211
        } else {
            0x8877_6655_4433_2211 & ((1u64 << (width * 8)) - 1)
        };
        assert_eq!(
            eval_selected_with_locals(&selector_instance.code, &[(value_id(1), 0)], value_id(1), 1)
                .unwrap(),
            expected,
            "packed load width {width}"
        );
    }
    assert!(selector().load_packed_bytes_to(RESULT, 9).is_err());
}

#[test]
fn alpha_encoded_scalar_load_and_store_execute_on_alpha_vm() {
    use runtime_abi::ScalarStorageCodec;

    let unsigned = |byte_size: u8| ScalarStorageCodec::Integer {
        byte_size,
        sign: IntegerSign::Unsigned,
    };
    let signed = |byte_size: u8| ScalarStorageCodec::Integer {
        byte_size,
        sign: IntegerSign::Signed,
    };
    #[rustfmt::skip]
    let cases = [
        (unsigned(1), 0xFEu64),
        (signed(1), (-5i64) as u64), (signed(1), 127),
        (signed(2), (-200i64) as u64),
        (signed(3), (-123_456i64) as u64),
        (signed(4), (-1_000_000i64) as u64),
        (unsigned(5), 0x0000_00AA_BBCC_DDEE),
        (signed(8), (-42i64) as u64), (signed(8), i64::MIN as u64),
        (unsigned(8), u64::MAX),
        (ScalarStorageCodec::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE), 1),
    ];

    for (codec, expected) in cases {
        let encoded = codec.encode().unwrap();
        let mut selector_instance = selector();
        // Local 0 = target scalar slot (pre-filled with sentinel 0x5555.. to catch over-writes/stale upper bytes).
        // Local 1..3 = 16-byte `{ address, codec }` descriptor.
        selector_instance.code.extend([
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
        selector_instance.emit_store_encoded_scalar(Value(value_id(1)));
        selector_instance.code.push(Instruction::LocalAddress(1));
        selector_instance.emit_load_encoded_scalar(value_id(2));
        assert_eq!(
            eval_selected_with_locals(
                &selector_instance.code,
                &[(value_id(1), expected), (value_id(2), 0)],
                value_id(2),
                3
            )
            .unwrap(),
            expected,
            "encoded scalar round-trip failed for {codec:?}"
        );
    }
}

#[test]
fn structural_byte_sequence_and_view_fields_execute_on_alpha_vm() {
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralArgument, StructuralFieldType,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    let u8_closed = closed_unsigned(8);
    let (bounded_type, shared_view_type, mutable_view_type, holder_type) =
        (type_id(1), type_id(2), type_id(3), type_id(4));
    let rows = vec![
        no_cleanup(structural_type(
            bounded_type,
            1,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity: 16 }),
        )),
        no_cleanup(structural_type(
            shared_view_type,
            2,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }),
        )),
        no_cleanup(structural_type(
            mutable_view_type,
            3,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        )),
        no_cleanup(packed_record_type(
            holder_type,
            vec![
                relevant_field(
                    field_id(1),
                    10,
                    StructuralFieldType::Structural(bounded_type),
                ),
                relevant_field(
                    field_id(2),
                    11,
                    StructuralFieldType::Structural(shared_view_type),
                ),
            ],
        )),
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let holder_words = (resolver.shape(holder_type).unwrap().byte_size as usize).div_ceil(8);
    // place_id(1) = Holder (owned), place_id(2) = source literal view, place_id(3) = second literal view.
    let mut instruction_selector = Selector {
        resolver: Some(resolver),
        ..selector()
    };
    instruction_selector.set_local_slots(&[(1, 0), (2, holder_words), (3, holder_words + 4)]);
    instruction_selector.set_place_type_ids(&[
        (1, holder_type),
        (2, shared_view_type),
        (3, shared_view_type),
    ]);
    instruction_selector.set_byte_locals([
        (place_id(2), LocalByteSequence::ViewSlot { writable: false }),
        (place_id(3), LocalByteSequence::ViewSlot { writable: false }),
    ]);
    instruction_selector.set_value_type_ids(&[(4, u8_closed)]);
    let owned_holder = owned_structural_arg(place_id(1));
    let shared_holder = shared_structural_arg(place_id(1));
    // Fail-closed: cannot write/store through SharedBorrow or write into immutable view field.
    for (holder, field) in [(&shared_holder, field_id(1)), (&owned_holder, field_id(2))] {
        assert!(
            instruction_selector
                .structural_byte_sequence_field_write(
                    holder,
                    Some(field),
                    &[],
                    value_id(2),
                    value_id(4)
                )
                .is_err()
        );
    }
    assert!(
        instruction_selector
            .structural_byte_sequence_field_store(
                &shared_holder,
                field_id(1),
                place_id(2),
                value_id(1)
            )
            .is_err()
    );
    assert!(
        instruction_selector
            .structural_byte_view_field_store(&shared_holder, Some(field_id(2)), &[], place_id(3))
            .is_err()
    );

    // Populate bounded field field_id(1) from literal "hello" (place_id(2)), overwrite byte 1 -> 'a',
    // and store view literal "world!" (place_id(3)) into view field field_id(2).
    instruction_selector
        .establish_byte_sequence_literal(place_id(2), b"hello")
        .unwrap();
    instruction_selector
        .establish_byte_sequence_literal(place_id(3), b"world!")
        .unwrap();
    instruction_selector
        .structural_byte_sequence_field_store(&owned_holder, field_id(1), place_id(2), value_id(1))
        .unwrap();
    instruction_selector
        .structural_byte_sequence_field_write(
            &owned_holder,
            Some(field_id(1)),
            &[],
            value_id(2),
            value_id(4),
        )
        .unwrap();
    instruction_selector
        .structural_byte_view_field_store(&owned_holder, Some(field_id(2)), &[], place_id(3))
        .unwrap();
    for (field, length_dest, index_value, read_dest) in [
        (field_id(1), value_id(5), value_id(2), value_id(6)),
        (field_id(2), value_id(7), value_id(3), value_id(8)),
    ] {
        instruction_selector
            .structural_byte_sequence_field_length(&owned_holder, Some(field), &[], length_dest)
            .unwrap();
        instruction_selector
            .structural_byte_sequence_field_read(
                &owned_holder,
                Some(field),
                &[],
                index_value,
                u8_closed,
                read_dest,
            )
            .unwrap();
    }
    // ByteSequenceOperand::Field (holder.f2 == "world!") and projected ByteSequenceOperand::Whole (holder.f1 != "hello").
    let field_f2 = ByteSequenceOperand::Field {
        source: shared_holder,
        field: field_id(2),
        length: value_id(7),
    };
    let projected_f1 = ByteSequenceOperand::Whole {
        source: StructuralArgument {
            place: place_id(1),
            access: StructuralAccess::SharedBorrow,
            path: vec![terminal_psi::StructuralPathSegment::Field(
                TerminalIdentityIndex(10),
            )]
            .into(),
        },
        length: value_id(5),
    };
    instruction_selector
        .byte_sequence_equal(
            &field_f2,
            &whole_byte_operand(place_id(3), value_id(7)),
            value_id(9),
        )
        .unwrap();
    instruction_selector
        .byte_sequence_equal(
            &projected_f1,
            &whole_byte_operand(place_id(2), value_id(5)),
            value_id(10),
        )
        .unwrap();
    #[rustfmt::skip]
    assert_eval_raw_outputs(
        &instruction_selector.code,
        &[(1, 5), (2, 1), (3, 5), (4, u64::from(b'a')), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0)],
        holder_words + 8,
        &[(5, 5), (6, u64::from(b'a')), (7, 6), (8, u64::from(b'!')), (9, 1), (10, 0)],
    );
}

#[test]
fn indirect_dispatch_stub_routes_and_traps_on_alpha_vm() {
    use super::super::{Tape, indirect_dispatch_code};
    let targets: Vec<MachineId> = [2u64, 5, 7, 11, 13, 19, 23]
        .into_iter()
        .map(machine_id)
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
    use semantic_vocabulary::{AtomicCellType, ClosedIntegerType, ClosedScalarType, ScalarType};
    use terminal_psi::{
        AtomicAccessEvent as Event, AtomicReadModifyWrite as Rmw, MemoryOrdering as Ord,
        StorageLocationQuery, StructuralTypeShape,
    };

    let u64_closed = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let i32_closed = ClosedIntegerType::new(IntegerSign::Signed, 32).unwrap();
    let u64_scalar = ClosedScalarType::Integer(u64_closed);
    let address_scalar = ClosedScalarType::Integer(ClosedIntegerType::address(64).unwrap());

    let atomic_decl = |id: u64, integer: ClosedIntegerType| {
        structural_type(
            type_id(id),
            id as u32,
            StructuralTypeShape::AtomicCell(
                AtomicCellType::from_scalar(ScalarType::Integer(integer.as_checking())).unwrap(),
            ),
        )
    };
    let declarations = vec![atomic_decl(1, u64_closed), atomic_decl(2, i32_closed)];
    let mut instruction_selector = Selector {
        resolver: Some(StructuralLayoutResolver::new(&declarations).unwrap()),
        native_geometry: Some(
            NativeGeometry::new(&declarations, target::NativeTarget::alpha_bootstrap()).unwrap(),
        ),
        ..selector()
    };
    instruction_selector.set_local_slots(&[(1, 0), (2, 1)]);
    instruction_selector.set_place_type_ids(&[(1, type_id(1)), (2, type_id(2))]);

    let (first_cell, second_cell) = (
        owned_structural_arg(place_id(1)),
        owned_structural_arg(place_id(2)),
    );

    // Observe Address & Alignment of place_id(1).
    for (query, output, scalar_type) in [
        (StorageLocationQuery::Address, value_id(10), address_scalar),
        (StorageLocationQuery::Alignment, value_id(11), u64_scalar),
    ] {
        instruction_selector
            .observe_storage_location(query, place_id(1), &[], &[], output, scalar_type)
            .unwrap();
    }

    // Store 40 into AtomicU64, fetch_add 2 -> old 40, fetch_xor 0x0f -> old 42, now 37,
    // compare_exchange(37, 99) -> old 37, load -> 99.
    // Signed i32 atomic: store -10, fetch_sub 5 -> old -10, load -> -15.
    #[rustfmt::skip]
    let events = [
        (&first_cell, u64_closed, Event::Store { value: value_id(1), ordering: Ord::Publish }, None),
        (&first_cell, u64_closed, Event::ReadModifyWrite { operation: Rmw::FetchAdd, operand: value_id(2), ordering: Ord::ReceivePublish }, Some(value_id(12))),
        (&first_cell, u64_closed, Event::ReadModifyWrite { operation: Rmw::FetchXor, operand: value_id(3), ordering: Ord::GlobalOrder }, Some(value_id(13))),
        (&first_cell, u64_closed, Event::CompareExchange { expected: value_id(4), replacement: value_id(5), success: Ord::GlobalOrder, failure: Ord::Receive }, Some(value_id(14))),
        (&first_cell, u64_closed, Event::Load { ordering: Ord::Receive }, Some(value_id(15))),
        (&second_cell, i32_closed, Event::Store { value: value_id(6), ordering: Ord::Publish }, None),
        (&second_cell, i32_closed, Event::ReadModifyWrite { operation: Rmw::FetchSub, operand: value_id(7), ordering: Ord::ReceivePublish }, Some(value_id(16))),
        (&second_cell, i32_closed, Event::Load { ordering: Ord::Receive }, Some(value_id(17))),
    ];
    for (cell, integer_type, event, result) in events {
        instruction_selector
            .atomic_access(cell, integer_type, 0, event, None, result)
            .unwrap();
    }

    #[rustfmt::skip]
    assert_eval_raw_outputs(
        &instruction_selector.code,
        &[
            (1, 40), (2, 2), (3, 0x0f), (4, 37), (5, 99), (6, (-10i64) as u64), (7, 5),
            (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0),
        ],
        2,
        &[
            (10, TEST_FRAME as u64), (11, 8), (12, 40), (13, 42),
            (14, 37), (15, 99), (16, (-10i64) as u64), (17, (-15i64) as u64),
        ],
    );
}

#[test]
fn raw_borrows_execute_on_alpha_vm() {
    use terminal_psi::{StructuralAccess, StructuralFieldType, TerminalIdentityIndex};

    let (u32_scalar, u32_closed, u64_scalar) = (
        unsigned_scalar(32),
        closed_unsigned(32),
        unsigned_scalar(64),
    );
    let (u32_ty, u64_ty, shared_u32_ref, mut_u32_ref, shared_u32_slice, mut_u32_slice) = (
        type_id(1),
        type_id(2),
        type_id(3),
        type_id(4),
        type_id(5),
        type_id(6),
    );

    let rows = vec![
        primitive_scalar_type(u32_ty, u32_scalar),
        primitive_scalar_type(u64_ty, u64_scalar),
        reference_type(shared_u32_ref, u32_ty, StructuralAccess::SharedBorrow),
        reference_type(mut_u32_ref, u32_ty, StructuralAccess::MutableBorrow),
        element_view_type(shared_u32_slice, u32_ty, StructuralAccess::SharedBorrow),
        element_view_type(mut_u32_slice, u32_ty, StructuralAccess::MutableBorrow),
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let shared_view = resolve_local_element_view(&resolver, shared_u32_slice).unwrap();
    let mut_view = resolve_local_element_view(&resolver, mut_u32_slice).unwrap();

    // 2. BorrowAt (scalar @u32 + slice @[u32]) and UpgradeMutability (scalar @u32 -> @mutable u32, slice @[u32] -> @mutable [u32]).
    let mut borrow_selector = Selector {
        resolver: Some(resolver),
        ..selector()
    };
    // place 1: backing 2x u32; 2/3: shared/upgraded @u32; 4/5: shared/upgraded @[u32].
    borrow_selector.set_local_slots(&[(1, 0), (2, 1), (3, 3), (4, 5), (5, 7)]);
    borrow_selector.set_place_type_ids(&[
        (1, u64_ty),
        (2, shared_u32_ref),
        (3, mut_u32_ref),
        (4, shared_u32_slice),
        (5, mut_u32_slice),
    ]);
    borrow_selector.set_scalar_ref_descriptors([place_id(2), place_id(3)]);
    borrow_selector.set_readonly_param_places([place_id(2)]);
    borrow_selector.set_element_views([(place_id(4), shared_view), (place_id(5), mut_view)]);
    borrow_selector.set_value_type_ids(&[(2, u32_closed), (4, u32_closed)]);

    // Obtain address of place_id(1) into value_id(1).
    borrow_selector.local_address(place_id(1)).unwrap();
    borrow_selector
        .code
        .push(Instruction::Mov(Value(value_id(1)), SCRATCH));
    // BorrowAt shared @u32 at &place_id(1), upgrade to @mutable u32, write 999, read back via shared ref!
    borrow_selector
        .borrow_at(place_id(2), value_id(1), None)
        .unwrap();
    // Negative check: plain establish_reference from readonly shared borrow must still fail closed!
    assert!(
        borrow_selector
            .establish_reference(place_id(3), place_id(2), &[], &[], false)
            .is_err()
    );
    borrow_selector
        .upgrade_mutability(place_id(3), place_id(2), &[], &[])
        .unwrap();
    borrow_selector.local_address(place_id(3)).unwrap();
    borrow_selector.emit_store_encoded_scalar(Value(value_id(2)));
    borrow_selector.local_address(place_id(2)).unwrap();
    borrow_selector.emit_load_encoded_scalar(value_id(10));

    // BorrowAt shared @[u32] (len = 2 = value_id(3)) at &place_id(1), upgrade to @mutable [u32], write idx 1 = 555, read both!
    borrow_selector
        .borrow_at(place_id(4), value_id(1), Some(value_id(3)))
        .unwrap();
    borrow_selector
        .upgrade_mutability(place_id(5), place_id(4), &[], &[])
        .unwrap();
    borrow_selector
        .element_view_write(place_id(5), value_id(5), value_id(4))
        .unwrap();
    borrow_selector
        .element_view_read(place_id(4), value_id(5), u32_closed, value_id(11))
        .unwrap();

    assert_eval_raw_outputs(
        &borrow_selector.code,
        &[(1, 0), (2, 999), (3, 2), (4, 555), (5, 1), (10, 0), (11, 0)],
        10,
        &[(10, 999), (11, 555)],
    );

    // 3. Structural record BorrowAt (@Record) + UpgradeMutability (@Record -> @mutable Record)
    // verifies that upgrading a local structural Reference copies its stored referent pointer.
    let (record_type, shared_rec_ref, mut_rec_ref) = (type_id(7), type_id(8), type_id(9));
    let mut record_rows = rows;
    record_rows.extend([
        packed_record_type(
            record_type,
            vec![
                relevant_field(field_id(1), 70, StructuralFieldType::Scalar(u32_scalar)),
                relevant_field(field_id(2), 71, StructuralFieldType::Scalar(u32_scalar)),
            ],
        ),
        reference_type(shared_rec_ref, record_type, StructuralAccess::SharedBorrow),
        reference_type(mut_rec_ref, record_type, StructuralAccess::MutableBorrow),
    ]);
    let mut record_selector = selector_with_resolver(&record_rows);
    record_selector.set_local_slots(&[(1, 0), (2, 1), (3, 2)]);
    record_selector.set_place_type_ids(&[(1, record_type), (2, shared_rec_ref), (3, mut_rec_ref)]);
    record_selector.set_readonly_param_places([place_id(2)]);
    record_selector.set_value_type_ids(&[(2, u32_closed), (3, u32_closed)]);
    record_selector.local_address(place_id(1)).unwrap();
    record_selector
        .code
        .push(Instruction::Mov(Value(value_id(1)), SCRATCH));
    record_selector
        .borrow_at(place_id(2), value_id(1), None)
        .unwrap();
    // Plain establish_reference from readonly shared structural ref must fail closed.
    assert!(
        record_selector
            .establish_reference(place_id(3), place_id(2), &[], &[], false)
            .is_err()
    );
    record_selector
        .upgrade_mutability(place_id(3), place_id(2), &[], &[])
        .unwrap();
    // Write field 71 through upgraded @mutable Record via Referent path, then read through shared @Record!
    let second_field_path = [
        terminal_psi::StructuralPathSegment::Referent,
        terminal_psi::StructuralPathSegment::Field(TerminalIdentityIndex(71)),
    ];
    record_selector
        .store_local_projected_scalar(place_id(3), &second_field_path, &[], value_id(2), 0, 4)
        .unwrap();
    record_selector
        .read_local_projected_scalar(
            place_id(2),
            &second_field_path,
            &[],
            u32_scalar,
            value_id(3),
        )
        .unwrap();
    assert_eval_raw_outputs(
        &record_selector.code,
        &[(1, 0), (2, 0xCAFE_1234), (3, 0)],
        4,
        &[(3, 0xCAFE_1234)],
    );
}

#[test]
fn activation_claims_execute_on_alpha_vm() {
    use calling_conventions::{ConventionalSumCaseLayout, PackedFieldLayout, ValueShape};
    use terminal_psi::{StructuralFieldType, StructuralTypeShape};

    let (u32_closed, u64_closed, i64_closed) =
        (closed_unsigned(32), closed_unsigned(64), closed_signed(64));
    let (claim_type, result_type) = (type_id(1), type_id(2));
    let (established_case, rejected_case) = (case_id(10), case_id(11));

    let rows = vec![
        primitive_scalar_type(claim_type, unsigned_scalar(64)),
        structural_type(
            result_type,
            2,
            StructuralTypeShape::Sum {
                cases: vec![
                    case_decl(
                        10,
                        10,
                        vec![relevant_field(
                            field_id(20),
                            20,
                            StructuralFieldType::Structural(claim_type),
                        )],
                    ),
                    case_decl(11, 11, vec![]),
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
        let mut claim_selector = selector_with_resolver(&rows);
        // total = 24 (sum) + 8 (backing len) + 32 (payload) = 64 bytes = 8 words.
        claim_selector.set_local_slots(&[(1, 0)]);
        claim_selector.set_value_type_ids(&[(1, u64_closed), (2, u32_closed)]);

        // Pre-poison backing length and payload words to verify zero_local_words clears them.
        claim_selector
            .code
            .push(Instruction::Imm(TEMP1, 0xDEAD_BEEF_CAFE_BABEu64));
        for offset in [24, 32, 40] {
            claim_selector
                .store_place_u64(place_id(1), offset, TEMP1)
                .unwrap();
        }

        claim_selector
            .establish_activation_claim(
                place_id(1),
                result_type,
                32,
                value_id(1),
                established_case,
                rejected_case,
                &establish_layout,
            )
            .unwrap();

        claim_selector.local_address(place_id(1)).unwrap();
        claim_selector
            .code
            .push(Instruction::Mov(Value(value_id(3)), SCRATCH)); // &place_id(1)
        claim_selector
            .load_le_bytes(value_id(2), 4, u32_closed)
            .unwrap(); // tag
        for (offset, destination) in [(8, 4), (16, 5), (24, 6), (32, 7), (40, 8)] {
            claim_selector
                .load_place_u64(place_id(1), offset, Value(value_id(destination)))
                .unwrap();
        }

        let raw_inputs = [
            (1, committed_val),
            (2, 99),
            (3, 0),
            (4, 0),
            (5, 0),
            (6, 0),
            (7, 99),
            (8, 99),
        ];
        let inputs: Vec<_> = raw_inputs
            .iter()
            .map(|&(id, value)| (value_id(id), value))
            .collect();
        let base_address =
            eval_selected_with_locals(&claim_selector.code, &inputs, value_id(3), 8).unwrap();
        assert_eval_raw_outputs(
            &claim_selector.code,
            &raw_inputs,
            8,
            &[
                (2, expected_tag),
                (4, base_address + 32),
                (5, committed_val),
                (6, committed_val),
                (7, 0),
                (8, 0),
            ],
        );
    }

    // 2. Fail-closed validation for EstablishActivationClaim.
    let mut bad_selector = selector_with_resolver(&rows);
    bad_selector.set_local_slots(&[(1, 0)]);
    bad_selector.set_value_type_ids(&[(1, i64_closed), (2, u64_closed)]);
    let mut bad_tag_layout = establish_layout.clone();
    bad_tag_layout.tag_shape = ValueShape::integer(8, 8);
    // Reject non-u64 committed value, swapped cases, and non-4-byte tag layout.
    for (committed, first_case, second_case, layout) in [
        (
            value_id(1),
            established_case,
            rejected_case,
            &establish_layout,
        ),
        (
            value_id(2),
            rejected_case,
            established_case,
            &establish_layout,
        ),
        (
            value_id(2),
            established_case,
            rejected_case,
            &bad_tag_layout,
        ),
    ] {
        assert!(
            bad_selector
                .establish_activation_claim(
                    place_id(1),
                    result_type,
                    32,
                    committed,
                    first_case,
                    second_case,
                    layout,
                )
                .is_err()
        );
    }

    // 3. SplitActivationClaim and MergeActivationClaim copy (ptr, len) and set tag 0.
    let split_layout = ConventionalSumLayout {
        shape: ValueShape::integer(40, 8),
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
        ..establish_layout.clone()
    };

    let mut divide_selector = selector();
    // place 1: source descriptor (2 words), place 2: split result (5 words), place 3: merge result (3 words)
    divide_selector.set_local_slots(&[(1, 0), (2, 2), (3, 7)]);
    divide_selector
        .store_place_u64(place_id(1), 0, Value(value_id(1)))
        .unwrap();
    divide_selector
        .store_place_u64(place_id(1), 8, Value(value_id(2)))
        .unwrap();
    divide_selector
        .divide_activation_claim(place_id(2), place_id(1), &split_layout, true)
        .unwrap();
    divide_selector
        .divide_activation_claim(place_id(3), place_id(1), &establish_layout, false)
        .unwrap();

    divide_selector.local_address(place_id(2)).unwrap();
    divide_selector
        .load_le_bytes(value_id(3), 4, u32_closed)
        .unwrap(); // split tag
    for (offset, destination) in [(8, 4), (16, 5), (24, 6), (32, 7)] {
        divide_selector
            .load_place_u64(place_id(2), offset, Value(value_id(destination)))
            .unwrap();
    }
    divide_selector.local_address(place_id(3)).unwrap();
    divide_selector
        .load_le_bytes(value_id(8), 4, u32_closed)
        .unwrap(); // merge tag
    for (offset, destination) in [(8, 9), (16, 10)] {
        divide_selector
            .load_place_u64(place_id(3), offset, Value(value_id(destination)))
            .unwrap();
    }

    #[rustfmt::skip]
    assert_eval_raw_outputs(
        &divide_selector.code,
        &[(1, 0x1000_2000), (2, 64), (3, 9), (4, 0), (5, 0), (6, 0), (7, 0), (8, 9), (9, 0), (10, 0)],
        10,
        &[(3, 0), (4, 0x1000_2000), (5, 64), (6, 0x1000_2000), (7, 64), (8, 0), (9, 0x1000_2000), (10, 64)],
    );

    // Fail-closed validation for divide_activation_claim.
    assert!(
        divide_selector
            .divide_activation_claim(place_id(2), place_id(1), &bad_tag_layout, true)
            .is_err()
    );
    let mut empty_fields_layout = establish_layout;
    empty_fields_layout.cases[0].fields.clear();
    assert!(
        divide_selector
            .divide_activation_claim(place_id(3), place_id(1), &empty_fields_layout, false)
            .is_err()
    );
}

#[test]
fn storage_and_access_references_execute_on_alpha_vm() {
    use abstract_operations::{
        AccessReferenceBacking, BorrowedExtentBacking, ResidentReferenceBacking,
    };
    use semantic_vocabulary::{ScalarType, StructuralDomainId};
    use terminal_psi::{
        ReferenceStorageView, ResidentReferenceSource, StructuralAccess, StructuralFieldType,
        StructuralPathSegment, TerminalIdentityIndex,
    };

    let domain_id = |raw| StructuralDomainId::new(raw).unwrap();
    let (u8_scalar, i8_scalar, u32_scalar, u64_scalar) = (
        unsigned_scalar(8),
        signed_scalar(8),
        unsigned_scalar(32),
        unsigned_scalar(64),
    );
    let (u8_closed, u32_closed, u64_closed, i64_closed) = (
        closed_unsigned(8),
        closed_unsigned(32),
        closed_unsigned(64),
        closed_signed(64),
    );
    let (u8_ty, i8_ty, u32_ty, bytes8_ty) = (type_id(1), type_id(2), type_id(3), type_id(4));
    let (ref_u8_shared, ref_i8_shared, ref_u32_shared, ref_u32_mut) =
        (type_id(5), type_id(6), type_id(7), type_id(8));
    let (record_type, ref_rec_shared, ref_rec_mut, owner_type) =
        (type_id(9), type_id(10), type_id(11), type_id(12));

    let field_decl = |raw: u32, scalar: ScalarType| {
        relevant_field(
            field_id(u64::from(raw)),
            raw,
            StructuralFieldType::Scalar(scalar),
        )
    };
    let rows = vec![
        primitive_scalar_type(u8_ty, u8_scalar),
        primitive_scalar_type(i8_ty, i8_scalar),
        primitive_scalar_type(u32_ty, u32_scalar),
        fixed_array_type(bytes8_ty, u8_ty, 8),
        reference_type(ref_u8_shared, u8_ty, StructuralAccess::SharedBorrow),
        reference_type(ref_i8_shared, i8_ty, StructuralAccess::SharedBorrow),
        reference_type(ref_u32_shared, u32_ty, StructuralAccess::SharedBorrow),
        reference_type(ref_u32_mut, u32_ty, StructuralAccess::MutableBorrow),
        packed_record_type(
            record_type,
            vec![field_decl(70, u32_scalar), field_decl(71, u32_scalar)],
        ),
        reference_type(ref_rec_shared, record_type, StructuralAccess::SharedBorrow),
        reference_type(ref_rec_mut, record_type, StructuralAccess::MutableBorrow),
        packed_record_type(
            owner_type,
            vec![field_decl(80, u64_scalar), field_decl(81, u64_scalar)],
        ),
    ];

    let storage_view =
        |byte_offset: ValueId, stored_scalar: Option<ScalarType>| ReferenceStorageView {
            byte_offset,
            window_end: None,
            stored_scalar,
        };

    // 1. Storage-backed EstablishReference: byte-window @u32 at offset 4,
    // same-width @u8 -> @i8 reinterpretation (0xFE -> -2), and byte-window @Record.
    let mut storage_selector = selector_with_resolver(&rows);
    storage_selector.set_local_slots(&[(1, 0), (2, 1), (3, 3), (4, 5), (5, 7), (6, 8)]);
    storage_selector.set_place_type_ids(&[
        (1, bytes8_ty),
        (2, ref_u32_shared),
        (3, ref_u8_shared),
        (4, ref_i8_shared),
        (5, ref_rec_shared),
        (6, ref_u32_mut),
    ]);
    storage_selector.set_scalar_ref_descriptors([
        place_id(2),
        place_id(3),
        place_id(4),
        place_id(6),
    ]);
    storage_selector.set_value_type_ids(&[
        (1, u64_closed),
        (2, u64_closed),
        (3, i64_closed),
        (10, u32_closed),
        (11, u8_closed),
        (12, u32_closed),
    ]);

    // Seed place_id(1) with 0x1234_5678_0000_00FE (low byte 0xFE = -2 as i8, upper u32 = 0x1234_5678).
    storage_selector
        .code
        .push(Instruction::Imm(TEMP1, 0x1234_5678_0000_00FEu64));
    storage_selector
        .store_place_u64(place_id(1), 0, TEMP1)
        .unwrap();

    // Byte-window recast @u32 at offset value_id(1) = 4, local @u8 -> @i8 reinterpret, and @Record at 0.
    for (destination_place, source_place, offset, stored_scalar) in [
        (place_id(2), place_id(1), value_id(1), None),
        (place_id(3), place_id(1), value_id(2), Some(u8_scalar)),
        (place_id(4), place_id(3), value_id(2), Some(u8_scalar)),
        (place_id(5), place_id(1), value_id(2), None),
    ] {
        storage_selector
            .establish_storage_reference(
                destination_place,
                source_place,
                &[],
                storage_view(offset, stored_scalar),
                &[],
            )
            .unwrap();
    }
    for (reference_place, output_value) in
        [(place_id(2), value_id(10)), (place_id(4), value_id(11))]
    {
        storage_selector.local_address(reference_place).unwrap();
        storage_selector.emit_load_encoded_scalar(output_value);
    }
    storage_selector
        .read_local_projected_scalar(
            place_id(5),
            &[
                StructuralPathSegment::Referent,
                StructuralPathSegment::Field(TerminalIdentityIndex(71)),
            ],
            &[],
            u32_scalar,
            value_id(12),
        )
        .unwrap();

    assert_eval_raw_outputs(
        &storage_selector.code,
        &[(1, 4), (2, 0), (3, 0), (10, 0), (11, 0), (12, 0)],
        10,
        &[(10, 0x1234_5678), (11, (-2i64) as u64), (12, 0x1234_5678)],
    );

    // Fail-closed: non-u64 byte_offset and readonly borrow escalation.
    assert!(
        storage_selector
            .establish_storage_reference(
                place_id(2),
                place_id(1),
                &[],
                storage_view(value_id(3), None),
                &[],
            )
            .is_err()
    );
    storage_selector.set_readonly_param_places([place_id(1)]);
    assert!(
        storage_selector
            .establish_storage_reference(
                place_id(6),
                place_id(1),
                &[],
                storage_view(value_id(1), None),
                &[],
            )
            .is_err()
    );

    // 2. EstablishAccessReference: Resident structural (@mutable Record) and scalar (@u32),
    // plus BorrowedExtent / Owned / Shared->Mutable fail-closed checks.
    let mut access_selector = selector_with_resolver(&rows);
    access_selector.set_local_slots(&[(1, 0), (2, 1), (3, 3), (4, 4)]);
    access_selector.set_place_type_ids(&[
        (1, record_type),
        (2, owner_type),
        (3, ref_rec_mut),
        (4, ref_u32_shared),
    ]);
    access_selector.set_scalar_ref_descriptors([place_id(4)]);
    access_selector.set_value_type_ids(&[(1, u32_closed), (2, u32_closed), (3, u32_closed)]);

    // Populate owner.base = &place_id(1), owner.len = 8.
    access_selector.local_address(place_id(1)).unwrap();
    access_selector.code.push(Instruction::Mov(TEMP1, SCRATCH));
    access_selector
        .store_place_u64(place_id(2), 0, TEMP1)
        .unwrap();
    access_selector.code.push(Instruction::Imm(TEMP1, 8));
    access_selector
        .store_place_u64(place_id(2), 8, TEMP1)
        .unwrap();

    let resident_backing = AccessReferenceBacking::Resident(ResidentReferenceBacking {
        owner: owner_type,
        schema: record_type,
        carrier: record_type,
        roles: ResidentReferenceSource {
            base: field_id(80),
            length: field_id(81),
            granted: domain_id(1),
            resident: domain_id(2),
        },
        placement_commitment: [0; 32],
    });
    let mutable_owner_argument = mutable_structural_arg(place_id(2));
    let shared_owner_argument = shared_structural_arg(place_id(2));

    access_selector
        .establish_access_reference(place_id(3), &mutable_owner_argument, &resident_backing, &[])
        .unwrap();
    // Write field 70 (+0) = 0xBEEF_4321 through the resident @mutable Record, then read
    // via resident @u32 (which points to +0) and directly via place_id(1).field(70)!
    access_selector
        .store_local_projected_scalar(
            place_id(3),
            &[
                StructuralPathSegment::Referent,
                StructuralPathSegment::Field(TerminalIdentityIndex(70)),
            ],
            &[],
            value_id(1),
            0,
            4,
        )
        .unwrap();
    access_selector
        .establish_access_reference(place_id(4), &shared_owner_argument, &resident_backing, &[])
        .unwrap();
    access_selector.local_address(place_id(4)).unwrap();
    access_selector.emit_load_encoded_scalar(value_id(2));
    access_selector
        .read_local_projected_scalar(
            place_id(1),
            &[StructuralPathSegment::Field(TerminalIdentityIndex(70))],
            &[],
            u32_scalar,
            value_id(3),
        )
        .unwrap();

    assert_eval_raw_outputs(
        &access_selector.code,
        &[(1, 0xBEEF_4321), (2, 0), (3, 0)],
        6,
        &[(2, 0xBEEF_4321), (3, 0xBEEF_4321)],
    );

    // Fail-closed: BorrowedExtent, Owned source, and Shared->Mutable escalation.
    let borrowed_extent = AccessReferenceBacking::BorrowedExtent(BorrowedExtentBacking {
        owner: owner_type,
        schema: record_type,
        carrier: record_type,
        base: field_id(80),
        length: field_id(81),
        granted: domain_id(1),
        placement_commitment: [0; 32],
    });
    let owned_owner_argument = owned_structural_arg(place_id(2));
    for (owner_argument, backing) in [
        (&mutable_owner_argument, &borrowed_extent),
        (&owned_owner_argument, &resident_backing),
        (&shared_owner_argument, &resident_backing),
    ] {
        assert!(
            access_selector
                .establish_access_reference(place_id(3), owner_argument, backing, &[])
                .is_err()
        );
    }
}

fn float_realization(
    format: semantic_vocabulary::IeeeFloatFormat,
    operation: target_vocabulary::IeeeFloatArithmeticOperation,
) -> target_vocabulary::NearestIeeeFloatArithmeticRealization {
    target_vocabulary::NearestIeeeFloatArithmeticRealization {
        operation,
        format,
        x86_scalar_fma: None,
    }
}

fn select_nearest_float_op(
    format: semantic_vocabulary::IeeeFloatFormat,
    operation: target_vocabulary::IeeeFloatArithmeticOperation,
    operand_types: &[ClosedScalarType],
    result_type: ClosedScalarType,
) -> Vec<Instruction> {
    let mut selector_instance = selector();
    let mut value_types = Vec::with_capacity(operand_types.len() + 1);
    let mut operands = Vec::with_capacity(operand_types.len());
    for (index, &operand_type) in operand_types.iter().enumerate() {
        let operand_id = value_id((index + 1) as u64);
        value_types.push((operand_id, operand_type));
        operands.push(operand_id);
    }
    let result_id = value_id((operand_types.len() + 1) as u64);
    value_types.push((result_id, result_type));
    selector_instance.set_value_types(value_types);
    selector_instance
        .nearest_ieee_float_arithmetic(result_id, float_realization(format, operation), &operands)
        .unwrap();
    selector_instance.code
}

fn select_uniform_float_op(
    format: semantic_vocabulary::IeeeFloatFormat,
    operation: target_vocabulary::IeeeFloatArithmeticOperation,
    arity: usize,
) -> Vec<Instruction> {
    let float_type = closed_float(format);
    let operand_types = vec![float_type; arity];
    select_nearest_float_op(format, operation, &operand_types, float_type)
}

fn eval_float_unary(code: &[Instruction], operand_bits: u64) -> u64 {
    eval_selected_with_locals(
        code,
        &[(value_id(1), operand_bits), (value_id(2), 99)],
        value_id(2),
        1,
    )
    .unwrap()
}

fn eval_float_binary(code: &[Instruction], left_bits: u64, right_bits: u64) -> u64 {
    eval_selected_with_locals(
        code,
        &[
            (value_id(1), left_bits),
            (value_id(2), right_bits),
            (value_id(3), 99),
        ],
        value_id(3),
        1,
    )
    .unwrap()
}

fn eval_float_ternary(
    code: &[Instruction],
    first_bits: u64,
    second_bits: u64,
    third_bits: u64,
) -> u64 {
    eval_selected_with_locals(
        code,
        &[
            (value_id(1), first_bits),
            (value_id(2), second_bits),
            (value_id(3), third_bits),
            (value_id(4), 99),
        ],
        value_id(4),
        1,
    )
    .unwrap()
}

#[track_caller]
fn assert_binary32_bits(actual_bits: u64, expected: f32, context: &str) {
    if expected.is_nan() {
        assert!(
            actual_bits < (1u64 << 32) && f32::from_bits(actual_bits as u32).is_nan(),
            "f32 {context} expected NaN, got {actual_bits:#x}"
        );
    } else {
        assert_eq!(
            actual_bits,
            u64::from(expected.to_bits()),
            "f32 {context} mismatch"
        );
    }
}

#[track_caller]
fn assert_binary64_bits(actual_bits: u64, expected: f64, context: &str) {
    if expected.is_nan() {
        assert!(
            f64::from_bits(actual_bits).is_nan(),
            "f64 {context} expected NaN, got {actual_bits:#x}"
        );
    } else {
        assert_eq!(actual_bits, expected.to_bits(), "f64 {context} mismatch");
    }
}

#[track_caller]
fn assert_binary64_rejections(
    value_types: &[(u64, ClosedScalarType)],
    cases: &[(u64, target_vocabulary::IeeeFloatArithmeticOperation, &[u64])],
) {
    let mut bad_selector = selector();
    bad_selector.set_value_types(
        value_types
            .iter()
            .map(|&(id, scalar)| (value_id(id), scalar)),
    );
    for &(result, operation, operands) in cases {
        let realization =
            float_realization(semantic_vocabulary::IeeeFloatFormat::Binary64, operation);
        let operand_ids: Vec<ValueId> = operands.iter().map(|&id| value_id(id)).collect();
        assert!(
            bad_selector
                .nearest_ieee_float_arithmetic(value_id(result), realization, &operand_ids)
                .is_err()
        );
    }
}

#[track_caller]
fn assert_float_binary_matrix(
    operation: target_vocabulary::IeeeFloatArithmeticOperation,
    f32_samples: &[(u64, u32)],
    f64_samples: &[u64],
    f32_oracle: impl Fn(f32, f32) -> f32,
    f64_oracle: impl Fn(f64, f64) -> f64,
) {
    use semantic_vocabulary::IeeeFloatFormat;
    let f32_code = select_uniform_float_op(IeeeFloatFormat::Binary32, operation, 2);
    for &(left_raw, left_bits) in f32_samples {
        for &(right_raw, right_bits) in f32_samples {
            assert_binary32_bits(
                eval_float_binary(&f32_code, left_raw, right_raw),
                f32_oracle(f32::from_bits(left_bits), f32::from_bits(right_bits)),
                &format!("{operation:?} ({left_bits:#x}, {right_bits:#x})"),
            );
        }
    }
    let f64_code = select_uniform_float_op(IeeeFloatFormat::Binary64, operation, 2);
    for &left_bits in f64_samples {
        for &right_bits in f64_samples {
            assert_binary64_bits(
                eval_float_binary(&f64_code, left_bits, right_bits),
                f64_oracle(f64::from_bits(left_bits), f64::from_bits(right_bits)),
                &format!("{operation:?} ({left_bits:#x}, {right_bits:#x})"),
            );
        }
    }
}

fn binary32_input(bits: u32) -> (u64, u32) {
    (u64::from(bits), bits)
}

fn dirty_binary32_input(upper_junk: u32, bits: u32) -> (u64, u32) {
    ((u64::from(upper_junk) << 32) | u64::from(bits), bits)
}

#[test]
fn ieee_float_compare_classify_and_policy_execute_on_alpha_vm() {
    use calling_conventions::{ConventionalSumCaseLayout, PackedFieldLayout, ValueShape};
    use semantic_vocabulary::{IeeeFloatComparisonOperation as Rel, IeeeFloatFormat};
    use terminal_psi::FloatResultPolicy;

    let (f32_closed, f64_closed, u64_closed) = (
        closed_float(IeeeFloatFormat::Binary32),
        closed_float(IeeeFloatFormat::Binary64),
        closed_unsigned(64),
    );
    let class_type = type_id(1);
    let one_byte_case = || ConventionalSumCaseLayout {
        fields: vec![PackedFieldLayout {
            shape: ValueShape::integer(1, 1),
            byte_offset: 4,
        }],
    };
    let class_layout = ConventionalSumLayout {
        shape: ValueShape::integer(8, 4),
        tag_byte_offset: 0,
        tag_shape: ValueShape::integer(4, 4),
        case_tag_values: None,
        common_fields: vec![],
        payload_byte_offset: 4,
        cases: vec![
            ConventionalSumCaseLayout { fields: vec![] },
            one_byte_case(),
            one_byte_case(),
            one_byte_case(),
            one_byte_case(),
        ],
        discriminant: SumDiscriminantEncoding::Tagged,
    };

    // 1. IeeeFloatCompare across all 6 relations for Binary32 (including dirty upper bits) and Binary64.
    #[rustfmt::skip]
    let f32_samples: &[f32] = &[
        f32::NEG_INFINITY, -f32::MAX, -1.5, -f32::MIN_POSITIVE, -f32::from_bits(1), -0.0, 0.0,
        f32::from_bits(1), f32::MIN_POSITIVE, 1.5, f32::MAX, f32::INFINITY,
        f32::from_bits(0x7fc0_0001), f32::from_bits(0xffc0_0001),
    ];
    #[rustfmt::skip]
    let f64_samples: &[f64] = &[
        f64::NEG_INFINITY, -f64::MAX, -1.5, -f64::MIN_POSITIVE, -f64::from_bits(1), -0.0, 0.0,
        f64::from_bits(1), f64::MIN_POSITIVE, 1.5, f64::MAX, f64::INFINITY,
        f64::from_bits(0x7ff8_0000_0000_0001), f64::from_bits(0xfff8_0000_0000_0001),
    ];
    let compare_expected =
        |relation, is_less: bool, is_equal: bool, is_greater: bool| match relation {
            Rel::Equal => is_equal,
            Rel::NotEqual => !is_equal,
            Rel::Less => is_less,
            Rel::LessOrEqual => is_less || is_equal,
            Rel::Greater => is_greater,
            Rel::GreaterOrEqual => is_greater || is_equal,
        };
    let select_compare = |format: IeeeFloatFormat, relation: Rel| {
        let float_type = closed_float(format);
        let mut selector_instance = selector();
        selector_instance.set_value_types([
            (value_id(1), float_type),
            (value_id(2), float_type),
            (
                value_id(3),
                ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
        ]);
        selector_instance
            .ieee_float_compare(value_id(3), relation, format, value_id(1), value_id(2))
            .unwrap();
        selector_instance.code
    };
    for relation in [
        Rel::Equal,
        Rel::NotEqual,
        Rel::Less,
        Rel::LessOrEqual,
        Rel::Greater,
        Rel::GreaterOrEqual,
    ] {
        let f32_code = select_compare(IeeeFloatFormat::Binary32, relation);
        for &left in f32_samples {
            for &right in f32_samples {
                let expected = u64::from(compare_expected(
                    relation,
                    left < right,
                    left == right,
                    left > right,
                ));
                let left_bits = (0xDEAD_BEEFu64 << 32) | u64::from(left.to_bits());
                assert_eq!(
                    eval_float_binary(&f32_code, left_bits, u64::from(right.to_bits())),
                    expected,
                    "f32 {relation:?} mismatch for {left} vs {right}"
                );
            }
        }
        let f64_code = select_compare(IeeeFloatFormat::Binary64, relation);
        for &left in f64_samples {
            for &right in f64_samples {
                let expected = u64::from(compare_expected(
                    relation,
                    left < right,
                    left == right,
                    left > right,
                ));
                assert_eq!(
                    eval_float_binary(&f64_code, left.to_bits(), right.to_bits()),
                    expected,
                    "f64 {relation:?} mismatch for {left} vs {right}"
                );
            }
        }
    }

    // 2. IeeeFloatClassify across all 5 classes + sign bit for Binary32 and Binary64.
    let check_classify = |format: IeeeFloatFormat, cases: &[(u64, u64)], label: &str| {
        let mut classify_selector = selector();
        classify_selector.set_locals([(place_id(1), 0)]);
        classify_selector.set_value_types([(value_id(1), closed_float(format))]);
        classify_selector
            .ieee_float_classify(place_id(1), class_type, format, value_id(1), &class_layout)
            .unwrap();
        classify_selector
            .load_place_u64(place_id(1), 0, Value(value_id(2)))
            .unwrap();
        for &(bits, expected) in cases {
            assert_eq!(
                eval_selected_with_locals(
                    &classify_selector.code,
                    &[(value_id(1), bits), (value_id(2), 99)],
                    value_id(2),
                    2
                )
                .unwrap(),
                expected,
                "{label} classify mismatch for bits={bits:#x}"
            );
        }
    };
    #[rustfmt::skip]
    check_classify(IeeeFloatFormat::Binary32, &[
        (u64::from(0x7fc0_0001u32), 0),
        ((0xFFFF_FFFFu64 << 32) | u64::from(0xffc0_0001u32), 0),
        (u64::from(f32::INFINITY.to_bits()), 1),
        (u64::from(f32::NEG_INFINITY.to_bits()), 1 | (1 << 32)),
        (u64::from(1.5f32.to_bits()), 2),
        (u64::from((-f32::MIN_POSITIVE).to_bits()), 2 | (1 << 32)),
        (1, 3),
        (u64::from(0x807f_ffffu32), 3 | (1 << 32)),
        (u64::from(0.0f32.to_bits()), 4),
        (u64::from((-0.0f32).to_bits()), 4 | (1 << 32)),
    ], "f32");
    #[rustfmt::skip]
    check_classify(IeeeFloatFormat::Binary64, &[
        (0x7ff8_0000_0000_0001, 0), (0xfff8_0000_0000_0001, 0),
        (f64::INFINITY.to_bits(), 1), (f64::NEG_INFINITY.to_bits(), 1 | (1 << 32)),
        (1.5f64.to_bits(), 2), ((-f64::MIN_POSITIVE).to_bits(), 2 | (1 << 32)),
        (1, 3), (0x800f_ffff_ffff_ffff, 3 | (1 << 32)),
        (0.0f64.to_bits(), 4), ((-0.0f64).to_bits(), 4 | (1 << 32)),
    ], "f64");

    // 3. FloatResultPolicy: Trapping and Saturating for Binary32 and Binary64.
    let trap_policy = FloatResultPolicy::Trapping {
        raw_result: value_id(1),
    };
    let saturating_policy = FloatResultPolicy::Saturating {
        raw_result: value_id(1),
        eligible: value_id(2),
    };
    {
        let mut trapping_selector = selector();
        trapping_selector.set_value_types([(value_id(1), f32_closed), (value_id(3), f32_closed)]);
        trapping_selector
            .float_result_policy(value_id(3), IeeeFloatFormat::Binary32, trap_policy)
            .unwrap();
        let eval_trap = |bits| {
            eval_selected_with_locals(
                &trapping_selector.code,
                &[(value_id(1), bits), (value_id(3), 0)],
                value_id(3),
                1,
            )
        };
        assert_eq!(
            eval_trap((0xCAFEu64 << 32) | u64::from((-f32::MAX).to_bits())).unwrap(),
            u64::from((-f32::MAX).to_bits())
        );
        for bad_bits in [
            f32::INFINITY.to_bits(),
            f32::NEG_INFINITY.to_bits(),
            0x7fc0_0001,
        ] {
            assert!(eval_trap(u64::from(bad_bits)).is_err());
        }
    }
    {
        let mut saturating_selector = selector();
        saturating_selector.set_value_types([
            (value_id(1), f64_closed),
            (
                value_id(2),
                ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            (value_id(3), f64_closed),
        ]);
        saturating_selector
            .float_result_policy(value_id(3), IeeeFloatFormat::Binary64, saturating_policy)
            .unwrap();
        for (bits, eligible, expected) in [
            (f64::INFINITY.to_bits(), 1, f64::MAX.to_bits()),
            (f64::NEG_INFINITY.to_bits(), 1, (-f64::MAX).to_bits()),
            (0x7ff8_0000_0000_0001, 1, 0x7ff8_0000_0000_0001),
            (f64::INFINITY.to_bits(), 0, f64::INFINITY.to_bits()),
        ] {
            assert_eq!(
                eval_float_binary(&saturating_selector.code, bits, eligible),
                expected
            );
        }
    }

    // 4. Fail-closed validation checks.
    let mut bad_selector = selector();
    bad_selector.set_locals([(place_id(1), 0)]);
    bad_selector.set_value_types([
        (value_id(1), u64_closed),
        (value_id(2), f64_closed),
        (value_id(3), u64_closed),
    ]);
    assert!(
        bad_selector
            .ieee_float_compare(
                value_id(3),
                Rel::Equal,
                IeeeFloatFormat::Binary64,
                value_id(1),
                value_id(2)
            )
            .is_err()
    );
    assert!(
        bad_selector
            .ieee_float_classify(
                place_id(1),
                class_type,
                IeeeFloatFormat::Binary64,
                value_id(1),
                &class_layout
            )
            .is_err()
    );
    assert!(
        bad_selector
            .float_result_policy(value_id(2), IeeeFloatFormat::Binary64, trap_policy)
            .is_err()
    );
    let mut bad_layout = class_layout;
    bad_layout.cases.pop();
    assert!(
        bad_selector
            .ieee_float_classify(
                place_id(1),
                class_type,
                IeeeFloatFormat::Binary64,
                value_id(2),
                &bad_layout
            )
            .is_err()
    );
}

#[test]
fn nearest_ieee_float_arithmetic_predicates_negate_minmax_compare_classify_on_alpha_vm() {
    use semantic_vocabulary::{IeeeFloatComparisonOperation as Rel, IeeeFloatFormat};
    use target_vocabulary::IeeeFloatArithmeticOperation as Op;

    let (f32_closed, f64_closed, u64_closed) = (
        closed_float(IeeeFloatFormat::Binary32),
        closed_float(IeeeFloatFormat::Binary64),
        closed_unsigned(64),
    );
    #[rustfmt::skip]
    let f32_samples: &[(u64, u32)] = &[
        binary32_input(0.0f32.to_bits()), dirty_binary32_input(0xDEAD_BEEF, (-0.0f32).to_bits()),
        binary32_input(1), dirty_binary32_input(0x8000_0001, 0x8000_0001),
        binary32_input(0x007f_ffff), binary32_input(0x807f_ffff),
        binary32_input(f32::MIN_POSITIVE.to_bits()), binary32_input((-f32::MIN_POSITIVE).to_bits()),
        binary32_input(1.5f32.to_bits()), binary32_input((-2.5f32).to_bits()),
        binary32_input(f32::INFINITY.to_bits()), binary32_input(f32::NEG_INFINITY.to_bits()),
        binary32_input(0x7fc0_1234), dirty_binary32_input(0xFFFF_FFFF, 0xff80_0001),
    ];
    #[rustfmt::skip]
    let f64_samples: &[u64] = &[
        0.0f64.to_bits(), (-0.0f64).to_bits(), 1, 0x8000_0000_0000_0001,
        0x000f_ffff_ffff_ffff, 0x800f_ffff_ffff_ffff,
        f64::MIN_POSITIVE.to_bits(), (-f64::MIN_POSITIVE).to_bits(),
        1.5f64.to_bits(), (-2.5f64).to_bits(), f64::INFINITY.to_bits(), f64::NEG_INFINITY.to_bits(),
        0x7ff8_0000_0000_1234, 0xfff0_0000_0000_0001,
    ];

    // 1. Predicates: IsNan, IsInfinite, IsFinite, IsNormal, IsSubnormal.
    let predicates: &[(Op, fn(f32) -> bool, fn(f64) -> bool)] = &[
        (Op::IsNan, f32::is_nan, f64::is_nan),
        (Op::IsInfinite, f32::is_infinite, f64::is_infinite),
        (Op::IsFinite, f32::is_finite, f64::is_finite),
        (Op::IsNormal, f32::is_normal, f64::is_normal),
        (Op::IsSubnormal, f32::is_subnormal, f64::is_subnormal),
    ];
    for &(operation, f32_pred, f64_pred) in predicates {
        let f32_code = select_nearest_float_op(
            IeeeFloatFormat::Binary32,
            operation,
            &[f32_closed],
            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        for &(raw_bits, bits) in f32_samples {
            assert_eq!(
                eval_float_unary(&f32_code, raw_bits),
                u64::from(f32_pred(f32::from_bits(bits))),
                "f32 {operation:?} bits={bits:#x}"
            );
        }
        let f64_code = select_nearest_float_op(
            IeeeFloatFormat::Binary64,
            operation,
            &[f64_closed],
            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        for &bits in f64_samples {
            assert_eq!(
                eval_float_unary(&f64_code, bits),
                u64::from(f64_pred(f64::from_bits(bits))),
                "f64 {operation:?} bits={bits:#x}"
            );
        }
    }

    // 2. Negate (exact IEEE 754 bit-level sign flip, normalizes f32 upper bits).
    let f32_neg = select_uniform_float_op(IeeeFloatFormat::Binary32, Op::Negate, 1);
    for &(raw_bits, bits) in f32_samples {
        assert_eq!(
            eval_float_unary(&f32_neg, raw_bits),
            u64::from(bits ^ 0x8000_0000),
            "f32 negate bits={bits:#x}"
        );
    }
    let f64_neg = select_uniform_float_op(IeeeFloatFormat::Binary64, Op::Negate, 1);
    for &bits in f64_samples {
        assert_eq!(
            eval_float_unary(&f64_neg, bits),
            bits ^ (1u64 << 63),
            "f64 negate bits={bits:#x}"
        );
    }

    // 3. Minimum and Maximum (exact FloatSemantics::minimum / maximum across all 196 pairs).
    for operation in [Op::Minimum, Op::Maximum] {
        let f32_code = select_uniform_float_op(IeeeFloatFormat::Binary32, operation, 2);
        for &(left_raw, left_bits) in f32_samples {
            for &(right_raw, right_bits) in f32_samples {
                let (left, right) = (f32::from_bits(left_bits), f32::from_bits(right_bits));
                let pick_left = if operation == Op::Minimum {
                    left < right
                } else {
                    left > right
                };
                assert_eq!(
                    eval_float_binary(&f32_code, left_raw, right_raw),
                    u64::from(if pick_left { left_bits } else { right_bits }),
                    "f32 {operation:?} ({left_bits:#x}, {right_bits:#x})"
                );
            }
        }
        let f64_code = select_uniform_float_op(IeeeFloatFormat::Binary64, operation, 2);
        for &left_bits in f64_samples {
            for &right_bits in f64_samples {
                let (left, right) = (f64::from_bits(left_bits), f64::from_bits(right_bits));
                let pick_left = if operation == Op::Minimum {
                    left < right
                } else {
                    left > right
                };
                assert_eq!(
                    eval_float_binary(&f64_code, left_bits, right_bits),
                    if pick_left { left_bits } else { right_bits },
                    "f64 {operation:?} ({left_bits:#x}, {right_bits:#x})"
                );
            }
        }
    }

    // 4. Compare and Classify via NearestIeeeFloatArithmetic.
    let compare_code = select_nearest_float_op(
        IeeeFloatFormat::Binary64,
        Op::Compare(Rel::Less),
        &[f64_closed, f64_closed],
        ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    assert_eq!(
        eval_float_binary(&compare_code, (-2.5f64).to_bits(), 1.5f64.to_bits()),
        1
    );
    assert_eq!(
        eval_float_binary(&compare_code, f64::NAN.to_bits(), 1.5f64.to_bits()),
        0
    );
    let classify_code = select_nearest_float_op(
        IeeeFloatFormat::Binary32,
        Op::Classify,
        &[f32_closed],
        u64_closed,
    );
    assert_eq!(
        eval_float_unary(
            &classify_code,
            (0xFFFFu64 << 32) | u64::from(0xffc0_0001u32)
        ),
        0
    );
    assert_eq!(
        eval_float_unary(&classify_code, u64::from((-0.0f32).to_bits())),
        4 | (1 << 32)
    );

    // 5. Fail-closed validation checks.
    assert_binary64_rejections(
        &[
            (1, u64_closed),
            (2, f64_closed),
            (3, f32_closed),
            (
                4,
                ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
        ],
        &[
            (4, Op::IsNan, &[2, 2]),
            (2, Op::Minimum, &[2]),
            (4, Op::IsNan, &[1]),
            (2, Op::IsNan, &[2]),
            (3, Op::Negate, &[2]),
            (4, Op::Classify, &[2]),
            (2, Op::FusedMultiplyAdd, &[2, 2]),
        ],
    );
}

#[test]
fn ieee_float_convert_from_integer_and_truncate_execute_on_alpha_vm() {
    use semantic_vocabulary::{IeeeFloatFormat, ScalarType};
    use target_vocabulary::{
        IeeeFloatArithmeticOperation as Op, IeeeFloatIntegerCarrier as Carrier,
        IeeeFloatToIntegerDomain as Domain,
    };

    let (f32_closed, f64_closed) = (
        closed_float(IeeeFloatFormat::Binary32),
        closed_float(IeeeFloatFormat::Binary64),
    );
    let carrier_closed = |carrier: Carrier| {
        ClosedScalarType::try_from(ScalarType::Integer(carrier.integer_type())).unwrap()
    };

    // 1. ConvertFormat: f32 -> f64 (widening).
    #[rustfmt::skip]
    let f32_to_f64_samples: &[(u64, u32)] = &[
        binary32_input(0.0f32.to_bits()), dirty_binary32_input(0xDEAD_BEEF, (-0.0f32).to_bits()),
        binary32_input(1), dirty_binary32_input(0xCAFE_BABE, 0x8000_0001),
        binary32_input(0x0040_0000), binary32_input(0x007f_ffff), binary32_input(0x807f_ffff),
        binary32_input(f32::MIN_POSITIVE.to_bits()), binary32_input((-f32::MIN_POSITIVE).to_bits()),
        binary32_input(1.5f32.to_bits()), binary32_input((-3.25f32).to_bits()),
        binary32_input(f32::MAX.to_bits()), binary32_input((-f32::MAX).to_bits()),
        binary32_input(f32::INFINITY.to_bits()), binary32_input(f32::NEG_INFINITY.to_bits()),
        binary32_input(0x7fc0_1234), binary32_input(0xff80_0001),
    ];
    let widen_code = select_nearest_float_op(
        IeeeFloatFormat::Binary64,
        Op::ConvertFormat,
        &[f32_closed],
        f64_closed,
    );
    for &(raw_bits, bits) in f32_to_f64_samples {
        assert_binary64_bits(
            eval_float_unary(&widen_code, raw_bits),
            f32::from_bits(bits) as f64,
            &format!("f32->f64 {bits:#x}"),
        );
    }

    // 2. ConvertFormat: f64 -> f32 (narrowing with round-to-nearest-even, subnormal & Inf carries).
    #[rustfmt::skip]
    let f64_to_f32_samples: &[u64] = &[
        0.0f64.to_bits(), (-0.0f64).to_bits(), 1, 0x8000_0000_0000_0001,
        0x368f_ffff_ffff_ffff, 0x3690_0000_0000_0000, 0x3690_0000_0000_0001, 0xb690_0000_0000_0001,
        0x36a8_0000_0000_0000, 0x36b4_0000_0000_0000, 0x36bc_0000_0000_0000,
        0x380f_ffff_dfff_ffff, 0x380f_ffff_e000_0000, 0xb80f_ffff_e000_0000,
        (f32::MIN_POSITIVE as f64).to_bits(),
        0x3ff0_0000_1000_0000, 0x3ff0_0000_1000_0001, 0x3ff0_0000_3000_0000,
        0x47ef_ffff_e000_0000, 0x47ef_ffff_efff_ffff, 0x47ef_ffff_f000_0000, 0xc7ef_ffff_f000_0000,
        f64::MAX.to_bits(), (-f64::MAX).to_bits(), f64::INFINITY.to_bits(), f64::NEG_INFINITY.to_bits(),
        0x7ff8_0000_0000_1234, 0xfff0_0000_0000_0001,
    ];
    let narrow_code = select_nearest_float_op(
        IeeeFloatFormat::Binary32,
        Op::ConvertFormat,
        &[f64_closed],
        f32_closed,
    );
    for &bits in f64_to_f32_samples {
        assert_binary32_bits(
            eval_float_unary(&narrow_code, bits),
            f64::from_bits(bits) as f32,
            &format!("f64->f32 {bits:#x}"),
        );
    }

    // 3. FromInteger across all 8 integer carriers -> f32 and f64.
    let i8_vals: &[i64] = &[i8::MIN as i64, -1, 0, 1, 42, i8::MAX as i64];
    let i16_vals: &[i64] = &[i16::MIN as i64, -1025, -1, 0, 1, i16::MAX as i64];
    #[rustfmt::skip]
    let i32_vals: &[i64] = &[
        i32::MIN as i64, -16_777_219, -16_777_217, -16_777_216, -1, 0, 1,
        16_777_216, 16_777_217, 16_777_219, i32::MAX as i64,
    ];
    #[rustfmt::skip]
    let i64_vals: &[i64] = &[
        i64::MIN, i64::MIN + 1, -(1i64 << 53) - 3, -(1i64 << 53) - 1, -(1i64 << 53), -16_777_217,
        -1, 0, 1, 3, 16_777_217, 1i64 << 53, (1i64 << 53) + 1, (1i64 << 53) + 3, i64::MAX - 1024, i64::MAX,
    ];
    let u8_vals: &[u64] = &[0, 1, 127, 128, 255];
    let u16_vals: &[u64] = &[0, 1, 32768, 65535];
    let u32_vals: &[u64] = &[0, 1, 16_777_216, 16_777_217, 16_777_219, u32::MAX as u64];
    #[rustfmt::skip]
    let u64_vals: &[u64] = &[
        0, 1, 16_777_217, (1u64 << 53) + 1, (1u64 << 53) + 3, (1u64 << 63) - 1, 1u64 << 63,
        (1u64 << 63) + 1024, (1u64 << 63) + 1025, (1u64 << 63) + 3072,
        (1u64 << 63) + (1u64 << 39), (1u64 << 63) + (3u64 << 39), u64::MAX,
    ];
    for carrier in Carrier::ALL {
        let source_type = carrier_closed(carrier);
        for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
            let code = select_nearest_float_op(
                format,
                Op::FromInteger(carrier),
                &[source_type],
                closed_float(format),
            );
            let check_signed = |values: &[i64]| {
                for &sample in values {
                    let expected = match format {
                        IeeeFloatFormat::Binary32 => u64::from((sample as f32).to_bits()),
                        IeeeFloatFormat::Binary64 => (sample as f64).to_bits(),
                    };
                    assert_eq!(
                        eval_float_unary(&code, sample as u64),
                        expected,
                        "FromInteger({carrier:?}) -> {format:?} {sample}"
                    );
                }
            };
            let check_unsigned = |values: &[u64]| {
                for &sample in values {
                    let expected = match format {
                        IeeeFloatFormat::Binary32 => u64::from((sample as f32).to_bits()),
                        IeeeFloatFormat::Binary64 => (sample as f64).to_bits(),
                    };
                    assert_eq!(
                        eval_float_unary(&code, sample),
                        expected,
                        "FromInteger({carrier:?}) -> {format:?} {sample}"
                    );
                }
            };
            match carrier {
                Carrier::I8 => check_signed(i8_vals),
                Carrier::I16 => check_signed(i16_vals),
                Carrier::I32 => check_signed(i32_vals),
                Carrier::I64 => check_signed(i64_vals),
                Carrier::U8 => check_unsigned(u8_vals),
                Carrier::U16 => check_unsigned(u16_vals),
                Carrier::U32 => check_unsigned(u32_vals),
                Carrier::U64 => check_unsigned(u64_vals),
            }
        }
    }

    // 4. TruncateToInteger across all 8 carriers x f32/f64 x Exact/Trapping/Saturating.
    #[rustfmt::skip]
    let trunc_f64_samples: &[f64] = &[
        0.0, -0.0, 0.5, -0.5, -0.999_999_999_999_999_9, -1.0, 1.75, -1.75,
        127.999_9, 128.0, -128.0, -128.999_9, -129.0, 255.999_9, 256.0,
        32_767.9, 32_768.0, -32_768.9, -32_769.0, 65_535.9, 65_536.0,
        2_147_483_647.9, 2_147_483_648.0, -2_147_483_648.999_9, -2_147_483_649.0,
        4_294_967_295.9, 4_294_967_296.0,
        9_223_372_036_854_774_784.0, 9_223_372_036_854_775_808.0,
        -9_223_372_036_854_775_808.0, -9_223_372_036_854_777_856.0,
        18_446_744_073_709_549_568.0, 18_446_744_073_709_551_616.0,
        f64::INFINITY, f64::NEG_INFINITY, f64::NAN,
    ];
    #[rustfmt::skip]
    let trunc_f32_samples: &[f32] = &[
        0.0, -0.0, -0.999_999_94, -1.0, 127.9, 128.0, -128.5, -129.0, 255.9, 256.0,
        -32_768.75, -32_769.0, -2_147_483_648.0, -2_147_483_904.0, 2_147_483_520.0, 2_147_483_648.0,
        4_294_967_040.0, 4_294_967_296.0, -9_223_372_036_854_775_808.0, -9_223_373_136_366_403_584.0,
        9_223_371_487_098_961_920.0, 9_223_372_036_854_775_808.0,
        18_446_742_974_197_923_840.0, 18_446_744_073_709_551_616.0,
        f32::INFINITY, f32::NEG_INFINITY, f32::NAN,
    ];
    let expected_trunc = |sample: f64, carrier: Carrier, domain: Domain| -> Option<u64> {
        let (bits, signed) = (carrier.bits(), carrier.is_signed());
        let min_i128: i128 = if signed { -(1i128 << (bits - 1)) } else { 0 };
        let max_i128: i128 = if signed {
            (1i128 << (bits - 1)) - 1
        } else {
            (1i128 << bits) - 1
        };
        let (min_u64, max_u64) = (min_i128 as i64 as u64, max_i128 as u64);
        if sample.is_nan() {
            return (domain == Domain::Saturating).then_some(0);
        }
        if sample.is_infinite() {
            return (domain == Domain::Saturating).then_some(if sample.is_sign_negative() {
                min_u64
            } else {
                max_u64
            });
        }
        let truncated = sample.trunc();
        if truncated < (min_i128 as f64) {
            return (domain == Domain::Saturating).then_some(min_u64);
        }
        // Notice: `max_i128 as f64` rounds UP to 2^(bits-1) or 2^bits for 64-bit;
        // compare strictly against `max_i128 + 1` which IS an exact power of two!
        if truncated >= ((max_i128 + 1) as f64) {
            return (domain == Domain::Saturating).then_some(max_u64);
        }
        let value = truncated as i128;
        Some(if signed {
            (value as i64) as u64
        } else {
            value as u64
        })
    };
    let check_trunc_result = |code: &[Instruction],
                              raw_bits: u64,
                              sample: f64,
                              carrier,
                              domain,
                              label: &str| {
        let result = eval_selected_with_locals(
            code,
            &[(value_id(1), raw_bits), (value_id(2), 99)],
            value_id(2),
            1,
        );
        match expected_trunc(sample, carrier, domain) {
            Some(expected) => assert_eq!(
                result.unwrap(),
                expected,
                "{label} trunc->{carrier:?} ({domain:?}) {sample}"
            ),
            None => assert!(
                result.is_err(),
                "{label} trunc->{carrier:?} ({domain:?}) should trap for {sample}, got {result:?}"
            ),
        }
    };

    for carrier in Carrier::ALL {
        let destination_type = carrier_closed(carrier);
        for domain in [Domain::Exact, Domain::Trapping, Domain::Saturating] {
            let operation = Op::TruncateToInteger {
                target: carrier,
                domain,
            };
            let f64_code = select_nearest_float_op(
                IeeeFloatFormat::Binary64,
                operation,
                &[f64_closed],
                destination_type,
            );
            for &sample in trunc_f64_samples {
                check_trunc_result(&f64_code, sample.to_bits(), sample, carrier, domain, "f64");
            }
            let f32_code = select_nearest_float_op(
                IeeeFloatFormat::Binary32,
                operation,
                &[f32_closed],
                destination_type,
            );
            for &sample in trunc_f32_samples {
                check_trunc_result(
                    &f32_code,
                    (0xABCDu64 << 32) | u64::from(sample.to_bits()),
                    sample as f64,
                    carrier,
                    domain,
                    "f32",
                );
            }
        }
    }

    // 5. Fail-closed type & arity checks for ConvertFormat, FromInteger, TruncateToInteger.
    assert_binary64_rejections(
        &[
            (1, f32_closed),
            (2, f64_closed),
            (3, carrier_closed(Carrier::I32)),
            (4, carrier_closed(Carrier::U32)),
        ],
        &[
            (2, Op::ConvertFormat, &[2]),
            (1, Op::ConvertFormat, &[1]),
            (2, Op::FromInteger(Carrier::I32), &[4]),
            (
                3,
                Op::TruncateToInteger {
                    target: Carrier::U32,
                    domain: Domain::Saturating,
                },
                &[2],
            ),
        ],
    );
}

#[test]
fn ieee_float_add_and_subtract_execute_on_alpha_vm() {
    use semantic_vocabulary::IeeeFloatFormat;
    use target_vocabulary::IeeeFloatArithmeticOperation as Op;

    let (f32_closed, f64_closed) = (
        closed_float(IeeeFloatFormat::Binary32),
        closed_float(IeeeFloatFormat::Binary64),
    );

    // 24 tricky f32 values covering signed zeros, dirty upper bits, min/max subnormals,
    // min/2*min normals, 1.0, 1.0+1ulp, 0.5ulp, 0.25ulp, tiny sticky bits, f32::MAX,
    // f32::MAX half-ulp overflow boundary, +/-Inf, and qNaN/sNaN.
    #[rustfmt::skip]
    let f32_samples: &[(u64, u32)] = &[
        binary32_input(0.0f32.to_bits()),
        dirty_binary32_input(0xDEAD_BEEF, (-0.0f32).to_bits()),
        binary32_input(1), binary32_input(0x8000_0001),
        binary32_input(0x007f_ffff), binary32_input(0x807f_ffff),
        binary32_input(f32::MIN_POSITIVE.to_bits()), binary32_input((-f32::MIN_POSITIVE).to_bits()),
        binary32_input((2.0f32 * f32::MIN_POSITIVE).to_bits()),
        binary32_input(1.0f32.to_bits()), binary32_input((-1.0f32).to_bits()),
        binary32_input(0x3f80_0001), // 1.0 + 1 ulp (odd LSB)
        binary32_input(0x3380_0000), // 2^-24 (0.5 ulp at 1.0)
        binary32_input(0x3380_0001), // 2^-24 + tiny sticky
        binary32_input(0x3300_0000), binary32_input(0xb300_0000), // +/- 2^-25
        binary32_input(1.5e-30f32.to_bits()), // far sticky bit
        binary32_input(f32::MAX.to_bits()), binary32_input((-f32::MAX).to_bits()),
        binary32_input(0x7380_0000), // 2^104 = 0.5 ulp at f32::MAX (overflows!)
        binary32_input(f32::INFINITY.to_bits()), binary32_input(f32::NEG_INFINITY.to_bits()),
        binary32_input(0x7fc0_0001), dirty_binary32_input(0xFFFF_FFFF, 0xff80_0001),
    ];

    // 24 tricky f64 values covering the exact same boundaries in binary64.
    #[rustfmt::skip]
    let f64_samples: &[u64] = &[
        0.0f64.to_bits(), (-0.0f64).to_bits(), 1, 0x8000_0000_0000_0001,
        0x000f_ffff_ffff_ffff, 0x800f_ffff_ffff_ffff,
        f64::MIN_POSITIVE.to_bits(), (-f64::MIN_POSITIVE).to_bits(),
        (2.0f64 * f64::MIN_POSITIVE).to_bits(),
        1.0f64.to_bits(), (-1.0f64).to_bits(),
        0x3ff0_0000_0000_0001, 0x3ca0_0000_0000_0000, 0x3ca0_0000_0000_0001,
        0x3c90_0000_0000_0000, 0xbc90_0000_0000_0000, 1.0e-100f64.to_bits(),
        f64::MAX.to_bits(), (-f64::MAX).to_bits(), 0x7ca0_0000_0000_0000,
        f64::INFINITY.to_bits(), f64::NEG_INFINITY.to_bits(),
        0x7ff8_0000_0000_0001, 0xfff0_0000_0000_0001,
    ];

    assert_float_binary_matrix(
        Op::Add,
        f32_samples,
        f64_samples,
        |left, right| left + right,
        |left, right| left + right,
    );
    assert_float_binary_matrix(
        Op::Subtract,
        f32_samples,
        f64_samples,
        |left, right| left - right,
        |left, right| left - right,
    );

    // Fail-closed arity & type checks for Add/Subtract.
    assert_binary64_rejections(
        &[(1, f32_closed), (2, f64_closed), (3, f64_closed)],
        &[
            (3, Op::Add, &[2]),
            (3, Op::Subtract, &[1, 2]),
            (1, Op::Add, &[2, 3]),
        ],
    );
}

#[test]
fn ieee_float_mul_div_sqrt_and_multiply_then_add_execute_on_alpha_vm() {
    use semantic_vocabulary::IeeeFloatFormat;
    use target_vocabulary::IeeeFloatArithmeticOperation as Op;

    let (f32_closed, f64_closed) = (
        closed_float(IeeeFloatFormat::Binary32),
        closed_float(IeeeFloatFormat::Binary64),
    );

    #[rustfmt::skip]
    let f32_samples: &[(u64, u32)] = &[
        binary32_input(0.0f32.to_bits()), dirty_binary32_input(0xDEAD_BEEF, (-0.0f32).to_bits()),
        binary32_input(1), binary32_input(0x8000_0001), binary32_input(0x0040_0000), binary32_input(0x007f_ffff),
        binary32_input(f32::MIN_POSITIVE.to_bits()), binary32_input(0x1a00_0000), binary32_input(0x1a00_0001),
        binary32_input(0.5f32.to_bits()), binary32_input(1.0f32.to_bits()), binary32_input((-1.0f32).to_bits()),
        binary32_input(0x3f7f_ffff), binary32_input(0x3f80_0001),
        binary32_input(1.5f32.to_bits()), binary32_input(2.0f32.to_bits()), binary32_input(3.0f32.to_bits()),
        binary32_input(0x5f80_0000), binary32_input(f32::MAX.to_bits()), binary32_input((-f32::MAX).to_bits()),
        binary32_input(f32::INFINITY.to_bits()), binary32_input(f32::NEG_INFINITY.to_bits()),
        binary32_input(0x7fc0_0001), dirty_binary32_input(0xFFFF_FFFF, 0xff80_0001),
    ];

    #[rustfmt::skip]
    let f64_samples: &[u64] = &[
        0.0f64.to_bits(), (-0.0f64).to_bits(), 1, 0x8000_0000_0000_0001,
        0x0008_0000_0000_0000, 0x000f_ffff_ffff_ffff, f64::MIN_POSITIVE.to_bits(),
        0x1e50_0000_0000_0000, 0x1e60_0000_0000_0000, 0x1e60_0000_0000_0001,
        0.5f64.to_bits(), 1.0f64.to_bits(), (-1.0f64).to_bits(),
        0x3fef_ffff_ffff_ffff, 0x3ff0_0000_0000_0001, 0x3ff0_0000_03ff_ffff,
        1.5f64.to_bits(), 2.0f64.to_bits(), 3.0f64.to_bits(), 0x5ff0_0000_0000_0000,
        f64::MAX.to_bits(), (-f64::MAX).to_bits(), f64::INFINITY.to_bits(), f64::NEG_INFINITY.to_bits(),
        0x7ff8_0000_0000_0001, 0xfff0_0000_0000_0001,
    ];

    // 1. Multiply & Divide matrices for f32 and f64.
    assert_float_binary_matrix(
        Op::Multiply,
        f32_samples,
        f64_samples,
        |left, right| left * right,
        |left, right| left * right,
    );
    assert_float_binary_matrix(
        Op::Divide,
        f32_samples,
        f64_samples,
        |left, right| left / right,
        |left, right| left / right,
    );

    // 2. SquareRoot across f32 (with dirty upper bits) and f64.
    #[rustfmt::skip]
    let sqrt_f32_extra: &[(u64, u32)] = &[
        binary32_input(2), binary32_input(3), binary32_input(0x0080_0001),
        binary32_input(0.25f32.to_bits()), binary32_input(4.0f32.to_bits()),
        binary32_input(9.0f32.to_bits()), binary32_input(1e-30f32.to_bits()), binary32_input(1e30f32.to_bits()),
    ];
    let f32_sqrt_code = select_uniform_float_op(IeeeFloatFormat::Binary32, Op::SquareRoot, 1);
    for &(raw_bits, bits) in f32_samples.iter().chain(sqrt_f32_extra.iter()) {
        assert_binary32_bits(
            eval_float_unary(&f32_sqrt_code, raw_bits),
            f32::from_bits(bits).sqrt(),
            &format!("sqrt {bits:#x}"),
        );
    }
    #[rustfmt::skip]
    let sqrt_f64_extra: &[u64] = &[
        2, 3, 0x0010_0000_0000_0001, 0.25f64.to_bits(), 4.0f64.to_bits(),
        9.0f64.to_bits(), 1e-200f64.to_bits(), 1e200f64.to_bits(),
    ];
    let f64_sqrt_code = select_uniform_float_op(IeeeFloatFormat::Binary64, Op::SquareRoot, 1);
    for &bits in f64_samples.iter().chain(sqrt_f64_extra.iter()) {
        assert_binary64_bits(
            eval_float_unary(&f64_sqrt_code, bits),
            f64::from_bits(bits).sqrt(),
            &format!("sqrt {bits:#x}"),
        );
    }

    // 3. MultiplyThenAdd (separate product rounding followed by addition rounding).
    let f32_mta_code = select_uniform_float_op(IeeeFloatFormat::Binary32, Op::MultiplyThenAdd, 3);
    #[rustfmt::skip]
    let cases_f32: &[(u32, u32, u32)] = &[
        (0x3f80_0001, 0x3f7f_fffe, (-1.0f32).to_bits()),
        (f32::MAX.to_bits(), 2.0f32.to_bits(), (-f32::MAX).to_bits()),
        (0.0f32.to_bits(), (-1.0f32).to_bits(), (-0.0f32).to_bits()),
        (0.0f32.to_bits(), 1.0f32.to_bits(), (-0.0f32).to_bits()),
        (1.5f32.to_bits(), 2.5f32.to_bits(), (-3.75f32).to_bits()),
        (f32::INFINITY.to_bits(), 0.0f32.to_bits(), 1.0f32.to_bits()),
    ];
    for &(left_bits, right_bits, addend_bits) in cases_f32 {
        let expected =
            (f32::from_bits(left_bits) * f32::from_bits(right_bits)) + f32::from_bits(addend_bits);
        assert_binary32_bits(
            eval_float_ternary(
                &f32_mta_code,
                (0xAAAAu64 << 32) | u64::from(left_bits),
                (0xBBBBu64 << 32) | u64::from(right_bits),
                (0xCCCCu64 << 32) | u64::from(addend_bits),
            ),
            expected,
            &format!("MultiplyThenAdd ({left_bits:#x}, {right_bits:#x}, {addend_bits:#x})"),
        );
    }
    let f64_mta_code = select_uniform_float_op(IeeeFloatFormat::Binary64, Op::MultiplyThenAdd, 3);
    #[rustfmt::skip]
    let cases_f64: &[(u64, u64, u64)] = &[
        (0x3ff0_0000_0000_0001, 0x3fef_ffff_ffff_fffe, (-1.0f64).to_bits()),
        (f64::MAX.to_bits(), 2.0f64.to_bits(), (-f64::MAX).to_bits()),
        (0.0f64.to_bits(), (-1.0f64).to_bits(), (-0.0f64).to_bits()),
        (0.0f64.to_bits(), 1.0f64.to_bits(), (-0.0f64).to_bits()),
        (1.5f64.to_bits(), 2.5f64.to_bits(), (-3.75f64).to_bits()),
        (f64::INFINITY.to_bits(), 0.0f64.to_bits(), 1.0f64.to_bits()),
    ];
    for &(left_bits, right_bits, addend_bits) in cases_f64 {
        let expected =
            (f64::from_bits(left_bits) * f64::from_bits(right_bits)) + f64::from_bits(addend_bits);
        assert_binary64_bits(
            eval_float_ternary(&f64_mta_code, left_bits, right_bits, addend_bits),
            expected,
            &format!("MultiplyThenAdd ({left_bits:#x}, {right_bits:#x}, {addend_bits:#x})"),
        );
    }

    // 4. Fail-closed arity & type checks.
    assert_binary64_rejections(
        &[
            (1, f32_closed),
            (2, f64_closed),
            (3, f64_closed),
            (4, f64_closed),
        ],
        &[
            (3, Op::Multiply, &[2]),
            (3, Op::Divide, &[1, 2]),
            (3, Op::SquareRoot, &[2, 3]),
            (4, Op::MultiplyThenAdd, &[2, 3]),
            (4, Op::MultiplyThenAdd, &[2, 3, 1]),
        ],
    );
}

#[test]
fn ieee_float_directed_binary_and_sqrt_execute_on_alpha_vm() {
    use semantic_vocabulary::IeeeFloatFormat;
    use target_vocabulary::{
        IeeeFloatArithmeticOperation as Op, IeeeFloatBinaryOperation as BinOp,
        IeeeFloatRoundingDirection as Dir,
    };

    let (f32_fmt, f64_fmt) = (IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64);
    let (f32_closed, f64_closed) = (closed_float(f32_fmt), closed_float(f64_fmt));
    let run_directed_binary = |format, operation, rounding, left, right| {
        eval_float_binary(
            &select_uniform_float_op(
                format,
                Op::DirectedBinary {
                    operation,
                    rounding,
                },
                2,
            ),
            left,
            right,
        )
    };
    let run_directed_sqrt = |format, rounding, operand| {
        eval_float_unary(
            &select_uniform_float_op(format, Op::DirectedSquareRoot { rounding }, 1),
            operand,
        )
    };
    let check_binary_cases = |format, cases: &[(BinOp, Dir, u64, u64, u64)]| {
        for &(operation, rounding, left, right, expected) in cases {
            assert_eq!(
                run_directed_binary(format, operation, rounding, left, right),
                expected
            );
        }
    };
    let check_binary_triples = |format, cases: &[(BinOp, u64, u64, u64, u64, u64)]| {
        for &(operation, left, right, toward_zero, toward_positive, toward_negative) in cases {
            for (rounding, expected) in [
                (Dir::TowardZero, toward_zero),
                (Dir::TowardPositive, toward_positive),
                (Dir::TowardNegative, toward_negative),
            ] {
                assert_eq!(
                    run_directed_binary(format, operation, rounding, left, right),
                    expected
                );
            }
        }
    };
    let check_sqrt_cases = |format, cases: &[(Dir, u64, u64)]| {
        for &(rounding, operand, expected) in cases {
            assert_eq!(run_directed_sqrt(format, rounding, operand), expected);
        }
    };

    // --- Binary32 ---
    let f32_bits = |value: f32| u64::from(value.to_bits());
    let (f32_p0, f32_n0) = (f32_bits(0.0), f32_bits(-0.0));
    let f32_n0_dirty = (0xDEAD_BEEFu64 << 32) | f32_n0;
    let (f32_min_sub, f32_neg_min_sub, f32_max_sub) =
        (1u64, u64::from(0x8000_0001u32), u64::from(0x007f_ffffu32));
    let (f32_min_norm, f32_tiny) = (f32_bits(f32::MIN_POSITIVE), f32_bits(1.0e-30));
    let (f32_one, f32_neg_one) = (f32_bits(1.0), f32_bits(-1.0));
    let (f32_one_up, f32_one_dn) = (f32_bits(1.0f32.next_up()), f32_bits(1.0f32.next_down()));
    let (f32_neg_one_up, f32_neg_one_dn) = (
        f32_bits((-1.0f32).next_up()),
        f32_bits((-1.0f32).next_down()),
    );
    let (f32_max, f32_neg_max) = (f32_bits(f32::MAX), f32_bits(-f32::MAX));
    let (f32_pinf, f32_ninf) = (f32_bits(f32::INFINITY), f32_bits(f32::NEG_INFINITY));
    let (f32_half, f32_two, f32_three) = (f32_bits(0.5), f32_bits(2.0), f32_bits(3.0));

    // Signed zero & exact cancellation rules across all 3 directed modes.
    for (rounding, cancel_zero) in [
        (Dir::TowardZero, f32_p0),
        (Dir::TowardPositive, f32_p0),
        (Dir::TowardNegative, f32_n0),
    ] {
        #[rustfmt::skip]
        check_binary_cases(f32_fmt, &[
            (BinOp::Add, rounding, f32_p0, f32_p0, f32_p0),
            (BinOp::Add, rounding, f32_n0_dirty, f32_n0_dirty, f32_n0),
            (BinOp::Add, rounding, f32_p0, f32_n0_dirty, cancel_zero),
            (BinOp::Subtract, rounding, f32_p0, f32_p0, cancel_zero),
            (BinOp::Add, rounding, f32_one, f32_neg_one, cancel_zero),
            (BinOp::Subtract, rounding, f32_one, f32_one, cancel_zero),
            (BinOp::Add, rounding, f32_pinf, f32_one, f32_pinf),
            (BinOp::Divide, rounding, f32_one, f32_p0, f32_pinf),
            (BinOp::Divide, rounding, f32_neg_one, f32_p0, f32_ninf),
        ]);
        // sqrt(-0.0) = -0.0 in every rounding mode.
        assert_eq!(run_directed_sqrt(f32_fmt, rounding, f32_n0_dirty), f32_n0);
    }

    // Tiny perturbations, subnormal underflow/carry, overflow, and 1/3 / -1/3.
    #[rustfmt::skip]
    check_binary_triples(f32_fmt, &[
        (BinOp::Add, f32_one, f32_tiny, f32_one, f32_one_up, f32_one),
        (BinOp::Subtract, f32_one, f32_tiny, f32_one_dn, f32_one, f32_one_dn),
        (BinOp::Add, f32_neg_one, f32_tiny, f32_neg_one_up, f32_neg_one_up, f32_neg_one),
        (BinOp::Subtract, f32_neg_one, f32_tiny, f32_neg_one, f32_neg_one, f32_neg_one_dn),
        (BinOp::Multiply, f32_min_sub, f32_half, f32_p0, f32_min_sub, f32_p0),
        (BinOp::Multiply, f32_neg_min_sub, f32_half, f32_n0, f32_n0, f32_neg_min_sub),
        (BinOp::Add, f32_max, f32_max, f32_max, f32_pinf, f32_max),
        (BinOp::Add, f32_neg_max, f32_neg_max, f32_neg_max, f32_neg_max, f32_ninf),
        (BinOp::Divide, f32_one, f32_three, 0x3eaa_aaaa, 0x3eaa_aaab, 0x3eaa_aaaa),
        (BinOp::Divide, f32_neg_one, f32_three, 0xbeaa_aaaa, 0xbeaa_aaaa, 0xbeaa_aaab),
    ]);
    #[rustfmt::skip]
    check_binary_cases(f32_fmt, &[
        (BinOp::Add, Dir::TowardPositive, f32_max, f32_one, f32_pinf),
        (BinOp::Multiply, Dir::TowardZero, f32_max, f32_two, f32_max),
        (BinOp::Multiply, Dir::TowardPositive, f32_max, f32_two, f32_pinf),
        (BinOp::Multiply, Dir::TowardPositive, f32_neg_max, f32_two, f32_neg_max),
        (BinOp::Multiply, Dir::TowardNegative, f32_neg_max, f32_two, f32_ninf),
        (BinOp::Divide, Dir::TowardZero, f32_max, f32_half, f32_max),
        (BinOp::Divide, Dir::TowardPositive, f32_max, f32_half, f32_pinf),
        (BinOp::Multiply, Dir::TowardPositive, f32_max_sub, f32_one_up, f32_min_norm),
        (BinOp::Multiply, Dir::TowardZero, f32_max_sub, f32_one_up, f32_max_sub),
    ]);
    check_sqrt_cases(
        f32_fmt,
        &[
            (Dir::TowardZero, f32_two, 0x3fb5_04f3),
            (Dir::TowardNegative, f32_two, 0x3fb5_04f3),
            (Dir::TowardPositive, f32_two, 0x3fb5_04f4),
        ],
    );
    for rounding in Dir::ALL {
        assert_eq!(run_directed_sqrt(f32_fmt, rounding, f32_bits(4.0)), f32_two);
    }

    // --- Binary64 ---
    let (f64_p0, f64_n0) = (0.0f64.to_bits(), (-0.0f64).to_bits());
    let (f64_min_sub, f64_neg_min_sub) = (1u64, 0x8000_0000_0000_0001u64);
    let (f64_one, f64_neg_one) = (1.0f64.to_bits(), (-1.0f64).to_bits());
    let (f64_one_up, f64_one_dn) = (1.0f64.next_up().to_bits(), 1.0f64.next_down().to_bits());
    let f64_tiny = 1.0e-100f64.to_bits();
    let (f64_max, f64_neg_max) = (f64::MAX.to_bits(), (-f64::MAX).to_bits());
    let (f64_pinf, f64_ninf) = (f64::INFINITY.to_bits(), f64::NEG_INFINITY.to_bits());
    let (f64_half, f64_two, f64_three) = (0.5f64.to_bits(), 2.0f64.to_bits(), 3.0f64.to_bits());

    #[rustfmt::skip]
    check_binary_cases(f64_fmt, &[
        (BinOp::Add, Dir::TowardNegative, f64_one, f64_neg_one, f64_n0),
        (BinOp::Add, Dir::TowardPositive, f64_one, f64_neg_one, f64_p0),
        (BinOp::Add, Dir::TowardPositive, f64_one, f64_tiny, f64_one_up),
        (BinOp::Subtract, Dir::TowardNegative, f64_one, f64_tiny, f64_one_dn),
        (BinOp::Add, Dir::TowardZero, f64_max, f64_max, f64_max),
        (BinOp::Add, Dir::TowardPositive, f64_max, f64_max, f64_pinf),
        (BinOp::Add, Dir::TowardPositive, f64_neg_max, f64_neg_max, f64_neg_max),
        (BinOp::Add, Dir::TowardNegative, f64_neg_max, f64_neg_max, f64_ninf),
        (BinOp::Multiply, Dir::TowardPositive, f64_min_sub, f64_half, f64_min_sub),
        (BinOp::Multiply, Dir::TowardNegative, f64_neg_min_sub, f64_half, f64_neg_min_sub),
        (BinOp::Multiply, Dir::TowardZero, f64_max, f64_two, f64_max),
        (BinOp::Divide, Dir::TowardZero, f64_one, f64_three, 0x3fd5_5555_5555_5555),
        (BinOp::Divide, Dir::TowardPositive, f64_one, f64_three, 0x3fd5_5555_5555_5556),
        (BinOp::Divide, Dir::TowardNegative, f64_neg_one, f64_three, 0xbfd5_5555_5555_5556),
        (BinOp::Divide, Dir::TowardPositive, f64_neg_one, f64_three, 0xbfd5_5555_5555_5555),
    ]);
    check_sqrt_cases(
        f64_fmt,
        &[
            (Dir::TowardZero, f64_two, 0x3ff6_a09e_667f_3bcc),
            (Dir::TowardNegative, f64_two, 0x3ff6_a09e_667f_3bcc),
            (Dir::TowardPositive, f64_two, 0x3ff6_a09e_667f_3bcd),
            (Dir::TowardNegative, f64_n0, f64_n0),
        ],
    );

    // Fail-closed arity/type checks.
    assert_binary64_rejections(
        &[(1, f32_closed), (2, f64_closed), (3, f64_closed)],
        &[
            (
                3,
                Op::DirectedBinary {
                    operation: BinOp::Add,
                    rounding: Dir::TowardNegative,
                },
                &[1, 2],
            ),
            (
                3,
                Op::DirectedSquareRoot {
                    rounding: Dir::TowardPositive,
                },
                &[2, 3],
            ),
        ],
    );
}

#[test]
fn ieee_float_fma_and_directed_fma_execute_on_alpha_vm() {
    use semantic_vocabulary::IeeeFloatFormat;
    use target_vocabulary::{
        IeeeFloatArithmeticOperation as Op, IeeeFloatRoundingDirection as Dir,
    };

    let (f32_closed, f64_closed) = (
        closed_float(IeeeFloatFormat::Binary32),
        closed_float(IeeeFloatFormat::Binary64),
    );

    // 1. Dense 12x12x12 = 1,728 triple oracle matrix for f32::mul_add (with dirty upper bits).
    #[rustfmt::skip]
    let f32_vals: &[(u64, u32)] = &[
        binary32_input(0.0f32.to_bits()), dirty_binary32_input(0xDEAD_BEEF, (-0.0f32).to_bits()),
        binary32_input(1), binary32_input(0x007f_ffff), binary32_input(0x3f80_0001), binary32_input(0x3f7f_fffe),
        binary32_input((-1.0f32).to_bits()), binary32_input(2.0f32.to_bits()),
        binary32_input(f32::MAX.to_bits()), binary32_input((-f32::MAX).to_bits()),
        binary32_input(f32::INFINITY.to_bits()), binary32_input(0x7fc0_0001),
    ];
    let f32_code = select_uniform_float_op(IeeeFloatFormat::Binary32, Op::FusedMultiplyAdd, 3);
    for &(left_raw, left_bits) in f32_vals {
        for &(right_raw, right_bits) in f32_vals {
            for &(addend_raw, addend_bits) in f32_vals {
                let expected = f32::from_bits(left_bits)
                    .mul_add(f32::from_bits(right_bits), f32::from_bits(addend_bits));
                assert_binary32_bits(
                    eval_float_ternary(&f32_code, left_raw, right_raw, addend_raw),
                    expected,
                    &format!("FMA ({left_bits:#x}, {right_bits:#x}, {addend_bits:#x})"),
                );
            }
        }
    }

    // 2. Dense 12x12x12 = 1,728 triple oracle matrix + deep-cancellation / medium-shift cases for f64::mul_add.
    #[rustfmt::skip]
    let f64_vals: &[u64] = &[
        0.0f64.to_bits(), (-0.0f64).to_bits(), 1, 0x000f_ffff_ffff_ffff,
        0x3ff0_0000_0000_0001, 0x3fef_ffff_ffff_fffe, (-1.0f64).to_bits(), 2.0f64.to_bits(),
        f64::MAX.to_bits(), (-f64::MAX).to_bits(), f64::INFINITY.to_bits(), 0x7ff8_0000_0000_0001,
    ];
    #[rustfmt::skip]
    let f64_extra: &[(u64, u64, u64)] = &[
        (0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001, 0xbff0_0000_0000_0002),
        (0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001, 0x3c80_0000_0000_0000),
        (0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001, 0xbc80_0000_0000_0000),
        (0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001, 0x3c30_0000_0000_0000),
        (0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001, 0x3970_0000_0000_0000),
        (0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001, 0xb970_0000_0000_0000),
        (0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001, 0x3930_0000_0000_0000),
        (0x3ff0_0000_0000_0001, 0x3ff0_0000_0000_0001, 0x3870_0000_0000_0000),
        (0x3c80_0000_0000_0001, 0x3ff0_0000_0000_0001, 1.0f64.to_bits()),
        (0x3970_0000_0000_0001, 0x3ff0_0000_0000_0001, (-1.0f64).to_bits()),
        (0x3ff0_0000_03ff_ffff, 0x3ff0_0000_03ff_ffff, (-1.0f64).to_bits()),
        (f64::INFINITY.to_bits(), 0.0f64.to_bits(), f64::INFINITY.to_bits()),
        (f64::INFINITY.to_bits(), (-1.0f64).to_bits(), f64::INFINITY.to_bits()),
        (0x8000_0000_0000_0001, 1, 0.0f64.to_bits()),
    ];
    let f64_code = select_uniform_float_op(IeeeFloatFormat::Binary64, Op::FusedMultiplyAdd, 3);
    let check_f64_fma = |left_bits, right_bits, addend_bits| {
        let expected = f64::from_bits(left_bits)
            .mul_add(f64::from_bits(right_bits), f64::from_bits(addend_bits));
        assert_binary64_bits(
            eval_float_ternary(&f64_code, left_bits, right_bits, addend_bits),
            expected,
            &format!("FMA ({left_bits:#x}, {right_bits:#x}, {addend_bits:#x})"),
        );
    };
    for &left_bits in f64_vals {
        for &right_bits in f64_vals {
            for &addend_bits in f64_vals {
                check_f64_fma(left_bits, right_bits, addend_bits);
            }
        }
    }
    for &(left_bits, right_bits, addend_bits) in f64_extra {
        check_f64_fma(left_bits, right_bits, addend_bits);
    }

    // 3. DirectedFusedMultiplyAdd across TowardZero, TowardPositive, TowardNegative (f32 and f64).
    let run_directed_fma = |format, rounding, left_bits, right_bits, addend_bits| {
        eval_float_ternary(
            &select_uniform_float_op(format, Op::DirectedFusedMultiplyAdd { rounding }, 3),
            left_bits,
            right_bits,
            addend_bits,
        )
    };
    let check_directed_fma = |format, cases: &[(Dir, u64, u64, u64, u64)]| {
        for &(rounding, left_bits, right_bits, addend_bits, expected) in cases {
            assert_eq!(
                run_directed_fma(format, rounding, left_bits, right_bits, addend_bits),
                expected
            );
        }
    };

    let f32_bits = |value: f32| u64::from(value.to_bits());
    let (f32_p0, f32_n0) = (0u64, f32_bits(-0.0));
    let (f32_one, f32_neg_one, f32_two) = (f32_bits(1.0), f32_bits(-1.0), f32_bits(2.0));
    let (f32_max, f32_pinf) = (f32_bits(f32::MAX), f32_bits(f32::INFINITY));
    #[rustfmt::skip]
    check_directed_fma(IeeeFloatFormat::Binary32, &[
        (Dir::TowardPositive, 1, 1, 1, 2),
        (Dir::TowardZero, 1, 1, 1, 1),
        (Dir::TowardNegative, 1, 1, 1, 1),
        (Dir::TowardNegative, 0x8000_0001, 1, f32_p0, 0x8000_0001),
        (Dir::TowardZero, 0x8000_0001, 1, f32_p0, f32_n0),
        (Dir::TowardNegative, f32_one, f32_neg_one, f32_one, f32_n0),
        (Dir::TowardPositive, f32_one, f32_neg_one, f32_one, f32_p0),
        (Dir::TowardNegative, f32_p0, f32_one, f32_n0, f32_n0),
        (Dir::TowardPositive, f32_p0, f32_one, f32_n0, f32_p0),
        (Dir::TowardZero, f32_max, f32_two, f32_one, f32_max),
        (Dir::TowardPositive, f32_max, f32_two, f32_one, f32_pinf),
    ]);

    let (f64_p0, f64_n0) = (0u64, (-0.0f64).to_bits());
    let (f64_one, f64_neg_one, f64_two) = (1.0f64.to_bits(), (-1.0f64).to_bits(), 2.0f64.to_bits());
    let (f64_max, f64_pinf) = (f64::MAX.to_bits(), f64::INFINITY.to_bits());
    #[rustfmt::skip]
    check_directed_fma(IeeeFloatFormat::Binary64, &[
        (Dir::TowardPositive, 1, 1, 1, 2),
        (Dir::TowardZero, 1, 1, 1, 1),
        (Dir::TowardNegative, 0x8000_0000_0000_0001, 1, f64_p0, 0x8000_0000_0000_0001),
        (Dir::TowardNegative, f64_one, f64_neg_one, f64_one, f64_n0),
        (Dir::TowardPositive, f64_one, f64_neg_one, f64_one, f64_p0),
        (Dir::TowardZero, f64_max, f64_two, f64_one, f64_max),
        (Dir::TowardPositive, f64_max, f64_two, f64_one, f64_pinf),
    ]);
    // Rescued overflow `f64::MAX * 2.0 + (-f64::MAX)` = f64::MAX in all directed modes!
    for rounding in Dir::ALL {
        assert_eq!(
            run_directed_fma(
                IeeeFloatFormat::Binary64,
                rounding,
                f64_max,
                f64_two,
                (-f64::MAX).to_bits()
            ),
            f64_max
        );
    }

    // 4. Fail-closed arity & type checks for FMA / DirectedFusedMultiplyAdd.
    assert_binary64_rejections(
        &[
            (1, f32_closed),
            (2, f64_closed),
            (3, f64_closed),
            (4, f64_closed),
        ],
        &[
            (4, Op::FusedMultiplyAdd, &[2, 3]),
            (
                4,
                Op::DirectedFusedMultiplyAdd {
                    rounding: Dir::TowardNegative,
                },
                &[2, 3, 1],
            ),
        ],
    );
}

#[test]
fn scalar_representation_view_handles_float_bitcasts() {
    use semantic_vocabulary::IeeeFloatFormat;

    let f32_ty = closed_float(IeeeFloatFormat::Binary32);
    let f64_ty = closed_float(IeeeFloatFormat::Binary64);
    let u32_ty = closed_unsigned(32);
    let i32_ty = closed_signed(32);
    let u64_ty = closed_unsigned(64);
    let i64_ty = closed_signed(64);

    let run = |source_type, destination_type, input: u64| -> u64 {
        let mut sel = selector();
        sel.set_value_types([(value_id(1), source_type), (value_id(2), destination_type)]);
        sel.scalar_representation_view(source_type, destination_type, value_id(2), value_id(1))
            .unwrap();
        eval_selected(&sel.code, &[(value_id(1), input)], value_id(2)).unwrap()
    };

    // f32 -> u32 masks away any junk upper bits; f32 -> i32 sign-extends bit 31.
    let neg_one_f32 = u64::from((-1.0f32).to_bits());
    let neg_one_i32_sext = (-1.0f32).to_bits() as i32 as i64 as u64;
    let neg_pi_f64 = (-std::f64::consts::PI).to_bits();
    for (source_type, destination_type, input, expected) in [
        (
            f32_ty,
            u32_ty,
            0xdead_beef_0000_0000 | neg_one_f32,
            neg_one_f32,
        ),
        (f32_ty, i32_ty, neg_one_f32, neg_one_i32_sext),
        (
            f32_ty,
            i32_ty,
            u64::from(1.5f32.to_bits()),
            u64::from(1.5f32.to_bits()),
        ),
        // i32 -> f32 masks sign-extended upper 32 bits to canonical low-32 IEEE bits.
        (i32_ty, f32_ty, neg_one_i32_sext, neg_one_f32),
        (u32_ty, f32_ty, neg_one_f32, neg_one_f32),
        // f64 <-> u64 / i64 preserves all 64 bits verbatim.
        (f64_ty, u64_ty, neg_pi_f64, neg_pi_f64),
        (f64_ty, i64_ty, neg_pi_f64, neg_pi_f64),
        (u64_ty, f64_ty, neg_pi_f64, neg_pi_f64),
        (i64_ty, f64_ty, neg_pi_f64, neg_pi_f64),
    ] {
        assert_eq!(run(source_type, destination_type, input), expected);
    }
}

#[test]
fn projected_case_membership_and_dispatch_follow_pointer_slots_and_indices() {
    use calling_conventions::{
        ConventionalSumCaseLayout, ConventionalSumLayout, PackedFieldLayout,
        SumDiscriminantEncoding,
    };
    use target_vocabulary::TargetCasePointerSlot;

    let u64_ty = closed_unsigned(64);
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
    // pointer_slots chases offset 0 (no pre-chase indices), then runtime index value_id(1)
    // with stride 16 selects element i of the backing array of sums.
    let pointer_slots = [TargetCasePointerSlot {
        byte_offset: 0,
        index_start: 0,
        index_end: 0,
        scalar_descriptor: false,
    }];
    let index_operand = runtime_index_operand(value_id(1), 16, 2, obligation_id(1));

    // Place 2 holds two backing 16-byte sum elements (32 bytes = 4 words):
    //   elem 0: tag=0, payload=0
    //   elem 1: tag=1, payload=777
    let setup_slice_backing = |second_type: ClosedScalarType| {
        let mut sel = selector();
        sel.set_locals([(place_id(1), 0), (place_id(2), 2)]);
        sel.set_value_types([
            (value_id(1), u64_ty),
            (value_id(2), second_type),
            (value_id(3), u64_ty),
        ]);
        sel.local_address(place_id(2)).unwrap();
        sel.code.push(Instruction::Mov(TEMP1, SCRATCH));
        sel.local_address(place_id(1)).unwrap();
        sel.code.push(Instruction::Store(SCRATCH, TEMP1));
        write_local_words(&mut sel, place_id(2), &[0, 0, 1, 777]);
        sel
    };

    let mut membership_selector = setup_slice_backing(ClosedScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));
    membership_selector
        .case_membership_projected(
            place_id(1),
            &pointer_slots,
            &[index_operand],
            1,
            0,
            8,
            SumDiscriminantEncoding::Tagged,
            value_id(2),
        )
        .unwrap();
    assert_eq!(
        eval_selected_with_locals(
            &membership_selector.code,
            &[(value_id(1), 0)],
            value_id(2),
            6
        )
        .unwrap(),
        0
    );
    assert_eq!(
        eval_selected_with_locals(
            &membership_selector.code,
            &[(value_id(1), 1)],
            value_id(2),
            6
        )
        .unwrap(),
        1
    );

    // Projected dispatch: select arm 0 (-> 10) vs arm 1 (-> payload + 100 = 877).
    let mut dispatch_selector = setup_slice_backing(u64_ty);
    let branches = [
        case_branch(block_id(2), 0, vec![]),
        case_branch(
            block_id(3),
            1,
            vec![CasePayloadLoad {
                field_byte_offset: 8,
                destination: value_id(2),
                scalar_type: u64_ty,
            }],
        ),
    ];
    dispatch_selector
        .emit_case_dispatch_projected(
            place_id(1),
            &pointer_slots,
            &[index_operand],
            0,
            &sum_layout,
            &branches,
        )
        .unwrap();
    let done = dispatch_selector.label();
    dispatch_selector.code.extend([
        Instruction::Label(Label::Block(dispatch_selector.machine, block_id(2))),
        Instruction::Imm(Value(value_id(3)), 10),
        Instruction::Jump(done),
        Instruction::Label(Label::Block(dispatch_selector.machine, block_id(3))),
        Instruction::Mov(SCRATCH, Value(value_id(2))),
        Instruction::Imm(RIGHT_SCRATCH, 100),
        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
        Instruction::Mov(Value(value_id(3)), SCRATCH),
        Instruction::Label(done),
    ]);
    assert_eq!(
        eval_selected_with_locals(
            &dispatch_selector.code,
            &[(value_id(1), 0), (value_id(2), 0)],
            value_id(3),
            6,
        )
        .unwrap(),
        10
    );
    assert_eq!(
        eval_selected_with_locals(
            &dispatch_selector.code,
            &[(value_id(1), 1), (value_id(2), 0)],
            value_id(3),
            6,
        )
        .unwrap(),
        877
    );

    // Fail-closed: scalar_descriptor pointer slot and out-of-bounds index range reject.
    let mut bad = selector();
    bad.set_locals([(place_id(1), 0)]);
    assert!(
        bad.emit_case_base_address(
            place_id(1),
            &[TargetCasePointerSlot {
                byte_offset: 0,
                index_start: 0,
                index_end: 0,
                scalar_descriptor: true,
            }],
            &[],
        )
        .is_err()
    );
    assert!(
        bad.emit_case_base_address(
            place_id(1),
            &[TargetCasePointerSlot {
                byte_offset: 0,
                index_start: 0,
                index_end: 2,
                scalar_descriptor: false,
            }],
            &[index_operand],
        )
        .is_err()
    );
}

#[test]
fn accessor_scalar_and_structural_read_write_swap_execute_on_alpha_vm() {
    use semantic_vocabulary::{AuthoredFieldStorage, ScalarType};
    use target_vocabulary::storage::AccessorTransfer;
    use terminal_psi::{
        AccessorValue, StructuralAccess, StructuralArgument, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralOperationResult,
        StructuralPathSegment, StructuralRecordStorage, StructuralTypeShape, TerminalAccessorKind,
        TerminalIdentityIndex,
    };

    let u64_ty = closed_unsigned(64);
    let i16_ty = closed_signed(16);

    // type_id(1): Token { a: u64, b: u64 } (16 bytes)
    // type_id(2): Accessor<Token> (0-byte marker record)
    // type_id(3): Accessor<i16> (0-byte marker record)
    // type_id(4): PlacedView { tok @ +0: type_id(2), delta @ +16: type_id(3) }
    // type_id(5): @mutable PlacedView (Reference { MutableBorrow, type_id(4) })
    let token_type = type_id(1);
    let token_accessor_type = type_id(2);
    let i16_accessor_type = type_id(3);
    let view_type = type_id(4);
    let view_reference_type = type_id(5);
    let declarations = vec![
        no_cleanup(packed_record_type(
            token_type,
            vec![
                relevant_field(
                    field_id(1),
                    10,
                    StructuralFieldType::Scalar(unsigned_scalar(64)),
                ),
                relevant_field(
                    field_id(2),
                    11,
                    StructuralFieldType::Scalar(unsigned_scalar(64)),
                ),
            ],
        )),
        no_cleanup(packed_record_type(token_accessor_type, vec![])),
        no_cleanup(packed_record_type(i16_accessor_type, vec![])),
        no_cleanup(structural_type(
            view_type,
            4,
            StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        storage: Some(AuthoredFieldStorage::Direct { byte_offset: 0 }),
                        ..relevant_field(
                            field_id(3),
                            20,
                            StructuralFieldType::Structural(token_accessor_type),
                        )
                    },
                    StructuralFieldDeclaration {
                        storage: Some(AuthoredFieldStorage::Direct { byte_offset: 16 }),
                        ..relevant_field(
                            field_id(4),
                            21,
                            StructuralFieldType::Structural(i16_accessor_type),
                        )
                    },
                ],
                storage: StructuralRecordStorage::Authored(
                    semantic_vocabulary::AuthoredRecordStorage {
                        byte_size: 24,
                        byte_alignment: 8,
                    },
                ),
            },
        )),
        no_cleanup(reference_type(
            view_reference_type,
            view_type,
            StructuralAccess::MutableBorrow,
        )),
    ];

    let native_geometry =
        NativeGeometry::new(&declarations, target::NativeTarget::alpha_bootstrap()).unwrap();
    let resolver = StructuralLayoutResolver::new(&declarations).unwrap();
    let token_shape = native_geometry.shape(token_type).unwrap();
    assert_eq!(token_shape.byte_size, 16);

    // Local frame layout (10 words):
    //   place_id(1) @ word 0: 24-byte backing storage ({ tok: (17, 101) @ +0, delta: -12i16 @ +16 })
    //   place_id(2) @ word 3: 8-byte @mutable PlacedView pointer -> &place_id(1)
    //   place_id(3) @ word 4: 16-byte replacement Token { a: 43, b: 303 }
    //   place_id(4) @ word 6: 16-byte displaced Token output from Swap
    //   place_id(5) @ word 8: 16-byte taken Token output from Take
    let mut instruction_selector = Selector {
        resolver: Some(resolver),
        native_geometry: Some(native_geometry),
        ..selector()
    };
    instruction_selector.set_local_slots(&[(1, 0), (2, 3), (3, 4), (4, 6), (5, 8)]);
    instruction_selector.set_place_type_ids(&[
        (1, view_type),
        (2, view_reference_type),
        (3, token_type),
        (4, token_type),
        (5, token_type),
    ]);
    instruction_selector.set_value_type_ids(&[
        (1, i16_ty),
        (2, i16_ty),
        (3, i16_ty),
        (4, i16_ty),
        (5, u64_ty),
        (6, u64_ty),
    ]);

    // Initialize backing place_id(1): tok = (17, 101), delta = -12i16;
    // place_id(2) = &place_id(1); place_id(3) = (43, 303).
    write_local_words(
        &mut instruction_selector,
        place_id(1),
        &[17, 101, (-12i16 as u16) as u64],
    );
    instruction_selector.local_address(place_id(1)).unwrap();
    instruction_selector
        .code
        .push(Instruction::Mov(TEMP1, SCRATCH));
    instruction_selector.local_address(place_id(2)).unwrap();
    instruction_selector
        .code
        .push(Instruction::Store(SCRATCH, TEMP1));
    write_local_words(&mut instruction_selector, place_id(3), &[43, 303]);

    let make_view_path = |identity: u32| StructuralArgument {
        place: place_id(2),
        access: StructuralAccess::MutableBorrow,
        path: vec![
            StructuralPathSegment::Referent,
            StructuralPathSegment::Field(TerminalIdentityIndex(identity)),
        ]
        .into(),
    };
    let token_location = make_view_path(20);
    let delta_location = make_view_path(21);

    // 1. Scalar i16 Read (-12) -> value_id(2), Swap (-12 -> +25 in value_id(1)) -> value_id(3), Read (+25) -> value_id(4).
    for (kind, replacement, result_value) in [
        (TerminalAccessorKind::Read, None, value_id(2)),
        (TerminalAccessorKind::Swap, Some(value_id(1)), value_id(3)),
        (TerminalAccessorKind::Read, None, value_id(4)),
    ] {
        instruction_selector
            .emit_accessor_access(
                &delta_location,
                &[],
                i16_accessor_type,
                kind,
                AccessorValue::Scalar(ScalarType::from(i16_ty)),
                16,
                true,
                &AccessorTransfer::Scalar { replacement },
                Some((result_value, i16_ty)),
            )
            .unwrap();
    }

    let emit_token_access = |target_selector: &mut Selector<'_>,
                             kind: TerminalAccessorKind,
                             stable: bool,
                             replacement_place: Option<PlaceId>,
                             displaced_place: PlaceId| {
        let displaced = StructuralOperationResult {
            place: displaced_place,
            structural_type: token_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: vec![].into(),
            projected_qualifications: vec![].into(),
            additional_input_qualifications: vec![].into(),
            qualification_establishments: vec![].into(),
            claims: vec![].into(),
        };
        target_selector.emit_accessor_access(
            &token_location,
            &[],
            token_accessor_type,
            kind,
            AccessorValue::Structural(token_type),
            128,
            stable,
            &AccessorTransfer::Structural {
                replacement: replacement_place.map(|place| (owned_structural_arg(place), vec![])),
                displaced: Some(displaced),
                shape: token_shape,
            },
            None,
        )
    };

    // 2. Structural Token Swap ((17, 101) -> (43, 303) from place_id(3), displaced -> place_id(4)),
    //    then Structural Token Take ((43, 303) -> place_id(5)).
    emit_token_access(
        &mut instruction_selector,
        TerminalAccessorKind::Swap,
        true,
        Some(place_id(3)),
        place_id(4),
    )
    .unwrap();
    emit_token_access(
        &mut instruction_selector,
        TerminalAccessorKind::Take,
        true,
        None,
        place_id(5),
    )
    .unwrap();

    // Load place_id(4).a + place_id(4).b into value_id(5) (17 + 101 = 118)
    // and place_id(5).a + place_id(5).b into value_id(6) (43 + 303 = 346).
    for (source_place, destination) in [(place_id(4), value_id(5)), (place_id(5), value_id(6))] {
        instruction_selector.local_address(source_place).unwrap();
        instruction_selector.code.extend([
            Instruction::Load(TEMP1, SCRATCH),
            Instruction::Add(SCRATCH, STRIDE),
            Instruction::Load(TEMP2, SCRATCH),
            Instruction::Add(TEMP1, TEMP2),
            Instruction::Mov(Value(destination), TEMP1),
        ]);
    }

    let neg12_sext = (-12i64) as u64;
    assert_eval_raw_outputs(
        &instruction_selector.code,
        &[(1, 25), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)],
        10,
        &[
            (2, neg12_sext),
            (3, neg12_sext),
            (4, 25),
            (5, 118),
            (6, 346),
        ],
    );

    // Fail-closed contract checks: non-stable structural transfer, mismatched accessor type, invalid width.
    assert!(
        emit_token_access(
            &mut instruction_selector,
            TerminalAccessorKind::Take,
            false,
            None,
            place_id(5),
        )
        .is_err()
    );
    for (accessor_type, bit_width) in [(token_accessor_type, 16u16), (i16_accessor_type, 24)] {
        assert!(
            instruction_selector
                .emit_accessor_access(
                    &delta_location,
                    &[],
                    accessor_type,
                    TerminalAccessorKind::Read,
                    AccessorValue::Scalar(ScalarType::from(i16_ty)),
                    bit_width,
                    true,
                    &AccessorTransfer::Scalar { replacement: None },
                    Some((value_id(2), i16_ty)),
                )
                .is_err()
        );
    }
}

#[test]
fn abort_call_continuation_selects_and_non_alpha_plan_fails_closed() {
    use calling_conventions::{CallSignature, evaluate_call_plan};
    use semantic_vocabulary::CrashCause;
    use terminal_psi::{CrashRouteBucket, CrashRouteGuard};

    let callee = machine_id(9);
    let mut abort_call = empty_alpha_call(callee);
    abort_call.crash_continuations = vec![CrashRouteBucket {
        cause: CrashCause::Abort,
        alternatives: vec![CrashRouteGuard::Truth],
    }]
    .into();

    // Calls carrying `crashes? Abort` continuations lower cleanly on Alpha.
    let mut sel_call = selector();
    sel_call.call(&abort_call, None, None).unwrap();
    assert_eq!(sel_call.code, [Instruction::Call(Label::Function(callee))]);

    // Negative twin: non-Alpha calling convention still fails closed with diagnostic context.
    let empty_signature = CallSignature {
        parameters: vec![],
        result: None,
    };
    let mut bad_call = abort_call;
    bad_call.call_plan = evaluate_call_plan(CallingPolicy::SystemVAMD64, &empty_signature).unwrap();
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
    use semantic_vocabulary::IntegerValue;

    let (i128_ty, u128_ty) = (signed_integer(128), unsigned_integer(128));
    let (i128_closed, u128_closed) = (closed_signed(128), closed_unsigned(128));
    let (i64_closed, u64_closed) = (closed_signed(64), closed_unsigned(64));

    let run_wide_with_inputs = |build: &dyn Fn(&mut Selector<'_>) -> Result<(), String>,
                                wide_values: &[(u64, usize)],
                                types: &[(u64, ClosedScalarType)],
                                narrow_inputs: &[(u64, u64)],
                                out_wide: u64|
     -> u128 {
        let mut instruction_selector = selector();
        instruction_selector
            .set_wide_values(wide_values.iter().map(|&(id, slot)| (value_id(id), slot)));
        instruction_selector.set_value_type_ids(types);
        build(&mut instruction_selector).unwrap();
        let slot = instruction_selector
            .wide_value_slot(value_id(out_wide))
            .unwrap();
        let local_words = wide_values
            .iter()
            .map(|&(_, slot)| slot + 2)
            .max()
            .unwrap_or(0);
        let inputs: Vec<_> = narrow_inputs
            .iter()
            .map(|&(id, value)| (value_id(id), value))
            .collect();
        eval_wide_slot(&instruction_selector.code, &inputs, slot, local_words)
    };
    let wide_slots = [(1, 0), (2, 2), (3, 4)];
    let unsigned_types = [(1, u128_closed), (2, u128_closed), (3, u128_closed)];
    let signed_types = [(1, i128_closed), (2, i128_closed), (3, i128_closed)];
    let run_wide_u = |build: &dyn Fn(&mut Selector<'_>) -> Result<(), String>| {
        run_wide_with_inputs(build, &wide_slots, &unsigned_types, &[], 3)
    };
    let run_wide_i = |build: &dyn Fn(&mut Selector<'_>) -> Result<(), String>| {
        run_wide_with_inputs(build, &wide_slots, &signed_types, &[], 3)
    };

    // 1. Add, Sub, Mul, Div, Rem (u128) including carry/borrow across bit 64 and d >= 2^127.
    #[rustfmt::skip]
    let u128_cases: &[(u128, u128)] = &[
        (0, 1), (u128::from(u64::MAX), 1), (u128::from(u64::MAX), u128::from(u64::MAX)),
        (u128::MAX, 1), (u128::MAX, 1u128 << 127), (u128::MAX, (1u128 << 127) + 7),
        (0x1234_5678_9abc_def0_fedc_ba98_7654_3210, 0x0000_0001_0000_0003),
    ];
    for &(left, right) in u128_cases {
        for (operation, expected) in [
            (Op::Add, left.wrapping_add(right)),
            (Op::Subtract, left.wrapping_sub(right)),
            (Op::Multiply, left.wrapping_mul(right)),
            (Op::Divide, left.wrapping_div(right)),
            (Op::Remainder, left.wrapping_rem(right)),
        ] {
            let got = run_wide_u(&|sel| {
                sel.wide_constant(value_id(1), IntegerValue::Unsigned(left))?;
                sel.wide_constant(value_id(2), IntegerValue::Unsigned(right))?;
                sel.arithmetic(
                    operation,
                    true,
                    u128_ty,
                    value_id(3),
                    value_id(1),
                    value_id(2),
                )
            });
            assert_eq!(got, expected, "u128 {operation:?}({left:#x}, {right:#x})");
        }
    }

    // 2. Signed i128 Add, Sub, Mul, Div, Rem including i128::MIN and negative combinations.
    #[rustfmt::skip]
    let i128_cases: &[(i128, i128)] = &[
        (i128::MIN, -1), (i128::MIN, 2), (i128::MAX, -3),
        (-1_000_000_000_000_000_000_000_000_000i128, 123_456_789_012_345i128),
        (-1_000_000_000_000_000_000_000_000_000i128, -123_456_789_012_345i128),
    ];
    for &(left, right) in i128_cases {
        for (operation, expected) in [
            (Op::Add, left.wrapping_add(right) as u128),
            (Op::Subtract, left.wrapping_sub(right) as u128),
            (Op::Multiply, left.wrapping_mul(right) as u128),
            (Op::Divide, left.wrapping_div(right) as u128),
            (Op::Remainder, left.wrapping_rem(right) as u128),
        ] {
            let got = run_wide_i(&|sel| {
                sel.wide_constant(value_id(1), IntegerValue::Signed(left))?;
                sel.wide_constant(value_id(2), IntegerValue::Signed(right))?;
                sel.arithmetic(
                    operation,
                    true,
                    i128_ty,
                    value_id(3),
                    value_id(1),
                    value_id(2),
                )
            });
            assert_eq!(got, expected, "i128 {operation:?}({left}, {right})");
        }
    }

    // 3. Bitwise NOT / AND / OR / XOR on 128-bit.
    let left_bits = 0xf0e1_d2c3_b4a5_9687_7869_5a4b_3c2d_1e0fu128;
    let right_bits = 0x0f1e_2d3c_4b5a_6978_8796_a5b4_c3d2_e1f0u128;
    assert_eq!(
        run_wide_u(&|sel| {
            sel.wide_constant(value_id(1), IntegerValue::Unsigned(left_bits))?;
            sel.bitwise_not(u128_ty, value_id(3), value_id(1))
        }),
        !left_bits
    );
    for (operation, expected) in [
        (integer::BitwiseOp::And, left_bits & right_bits),
        (integer::BitwiseOp::Or, left_bits | right_bits),
        (integer::BitwiseOp::Xor, left_bits ^ right_bits),
    ] {
        let got = run_wide_u(&|sel| {
            sel.wide_constant(value_id(1), IntegerValue::Unsigned(left_bits))?;
            sel.wide_constant(value_id(2), IntegerValue::Unsigned(right_bits))?;
            sel.bitwise(operation, u128_ty, value_id(3), value_id(1), value_id(2))
        });
        assert_eq!(got, expected, "u128 bitwise {operation:?}");
    }

    // 4. Shifts (left, logical right, arithmetic right) across bit-64 boundary.
    let shift_val_u = 0x8000_0000_0000_0001_0000_0000_0000_0005u128;
    let shift_val_i = shift_val_u as i128;
    let shift_slots = [(1, 0), (3, 2)];
    for count in [0u32, 1, 63, 64, 65, 127, 130] {
        for (is_right, is_signed, expected, label) in [
            (false, false, shift_val_u.wrapping_shl(count), "u128 shl"),
            (true, false, shift_val_u.wrapping_shr(count), "u128 lshr"),
            (
                true,
                true,
                shift_val_i.wrapping_shr(count) as u128,
                "i128 ashr",
            ),
        ] {
            let (int_type, closed_type, initial_value) = if is_signed {
                (i128_ty, i128_closed, IntegerValue::Signed(shift_val_i))
            } else {
                (u128_ty, u128_closed, IntegerValue::Unsigned(shift_val_u))
            };
            let got = run_wide_with_inputs(
                &|sel| {
                    sel.wide_constant(value_id(1), initial_value)?;
                    sel.shift(
                        is_right,
                        true,
                        int_type,
                        false,
                        value_id(3),
                        value_id(1),
                        value_id(4),
                    )
                },
                &shift_slots,
                &[(1, closed_type), (3, closed_type), (4, u64_closed)],
                &[(4, u64::from(count))],
                3,
            );
            assert_eq!(got, expected, "{label} {count}");
        }
    }

    // 5. Comparisons (Equal, Less, LessOrEqual) on signed, unsigned, and mixed signed/unsigned.
    for &(left, right) in &[(-1i128, 0u128), (0i128, 0u128), (5i128, 1u128 << 100)] {
        for (predicate, expected) in [
            (Cmp::Equal, left >= 0 && (left as u128) == right),
            (Cmp::LessThan, left < 0 || (left as u128) < right),
            (Cmp::LessOrEqual, left < 0 || (left as u128) <= right),
        ] {
            let mut sel = selector();
            sel.set_wide_values([(value_id(1), 0), (value_id(2), 2)]);
            sel.set_value_types([(value_id(1), i128_closed), (value_id(2), u128_closed)]);
            sel.wide_constant(value_id(1), IntegerValue::Signed(left))
                .unwrap();
            sel.wide_constant(value_id(2), IntegerValue::Unsigned(right))
                .unwrap();
            sel.compare(
                predicate,
                [i128_closed, u128_closed],
                value_id(3),
                value_id(1),
                value_id(2),
            )
            .unwrap();
            assert_eq!(
                eval_selected_with_locals(&sel.code, &[], value_id(3), 4).unwrap(),
                u64::from(expected),
                "mixed cmp {predicate:?}({left}, {right})"
            );
        }
    }

    // 6. Widen narrow -> wide and exact cast wide -> narrow.
    for (destination_type, source_type, narrow_input, expected) in [
        (i128_closed, i64_closed, (-42i64) as u64, (-42i128) as u128),
        (u128_closed, u64_closed, u64::MAX, u128::from(u64::MAX)),
    ] {
        assert_eq!(
            run_wide_with_inputs(
                &|sel| sel.wide_cast_or_widen(value_id(3), value_id(4)),
                &[(3, 0)],
                &[(3, destination_type), (4, source_type)],
                &[(4, narrow_input)],
                3,
            ),
            expected
        );
    }

    // 7. Saturating u128 add/sub.
    for (operation, left, right, expected) in [
        (SatOp::Add, u128::MAX - 5, 10u128, u128::MAX),
        (SatOp::Subtract, 5, 10, 0),
    ] {
        assert_eq!(
            run_wide_u(&|sel| {
                sel.wide_constant(value_id(1), IntegerValue::Unsigned(left))?;
                sel.wide_constant(value_id(2), IntegerValue::Unsigned(right))?;
                sel.saturating_binary(operation, u128_ty, value_id(3), value_id(1), value_id(2))
            }),
            expected
        );
    }
}

fn packed_argument(index: u64) -> terminal_psi::StructuralArgument {
    shared_structural_arg(place_id(index))
}

fn write_packed_16(selector: &mut Selector<'_>, place: PlaceId, bytes: [u8; 16]) {
    write_local_words(
        selector,
        place,
        &[
            u64::from_le_bytes(bytes[..8].try_into().unwrap()),
            u64::from_le_bytes(bytes[8..].try_into().unwrap()),
        ],
    );
}

fn read_packed_16(selector: Selector<'_>, slot: usize) -> [u8; 16] {
    eval_wide_slot(&selector.code, &[], slot, slot + 2).to_le_bytes()
}

fn run_packed_16(
    inputs: &[[u8; 16]],
    emit: impl FnOnce(&mut Selector<'_>, PlaceId) -> Result<(), String>,
) -> [u8; 16] {
    // Each operand takes two words. The last slot holds the result.
    let mut selector = selector();
    selector.set_locals((0..=inputs.len()).map(|index| (place_id(index as u64 + 1), index * 2)));
    for (index, &bytes) in inputs.iter().enumerate() {
        write_packed_16(&mut selector, place_id(index as u64 + 1), bytes);
    }
    emit(&mut selector, place_id(inputs.len() as u64 + 1)).unwrap();
    read_packed_16(selector, inputs.len() * 2)
}

fn run_unary_16(
    operation: semantic_vocabulary::PackedIntegerUnaryOperation,
    input: [u8; 16],
) -> [u8; 16] {
    run_packed_16(&[input], |selector, result| {
        selector.packed_integer_unary(result, operation, &packed_argument(1))
    })
}

fn run_binary_16(
    operation: semantic_vocabulary::PackedIntegerBinaryOperation,
    left: [u8; 16],
    right: [u8; 16],
) -> [u8; 16] {
    run_packed_16(&[left, right], |selector, result| {
        selector.packed_integer_binary(result, operation, &packed_argument(1), &packed_argument(2))
    })
}

fn run_ternary_16(
    operation: semantic_vocabulary::PackedIntegerTernaryOperation,
    first: [u8; 16],
    second: [u8; 16],
    third: [u8; 16],
) -> [u8; 16] {
    run_packed_16(&[first, second, third], |selector, result| {
        selector.packed_integer_ternary(
            result,
            operation,
            &packed_argument(1),
            &packed_argument(2),
            &packed_argument(3),
        )
    })
}

trait LaneBytes: Copy {
    const WIDTH: usize;
    fn write_le(self, destination: &mut [u8]);
    fn read_le(source: &[u8]) -> Self;
}

macro_rules! impl_lane_bytes {
    ($($lane_type:ty),* $(,)?) => {
        $(impl LaneBytes for $lane_type {
            const WIDTH: usize = std::mem::size_of::<$lane_type>();
            fn write_le(self, destination: &mut [u8]) {
                destination.copy_from_slice(&self.to_le_bytes());
            }
            fn read_le(source: &[u8]) -> Self {
                Self::from_le_bytes(source.try_into().unwrap())
            }
        })*
    };
}
impl_lane_bytes!(i16, u16, i32, u32, i64, u64, f32, f64);

fn pack_16<T: LaneBytes, const LANES: usize>(lanes: [T; LANES]) -> [u8; 16] {
    let mut bytes = [0u8; 16];
    for (lane_index, lane) in lanes.into_iter().enumerate() {
        lane.write_le(&mut bytes[lane_index * T::WIDTH..(lane_index + 1) * T::WIDTH]);
    }
    bytes
}

fn unpack_16<T: LaneBytes, const LANES: usize>(bytes: [u8; 16]) -> [T; LANES] {
    std::array::from_fn(|lane_index| {
        T::read_le(&bytes[lane_index * T::WIDTH..(lane_index + 1) * T::WIDTH])
    })
}

fn pack_lanes<T: LaneBytes>(lanes: &[T]) -> Vec<u8> {
    let mut bytes = vec![0u8; lanes.len() * T::WIDTH];
    for (lane_index, &lane) in lanes.iter().enumerate() {
        lane.write_le(&mut bytes[lane_index * T::WIDTH..(lane_index + 1) * T::WIDTH]);
    }
    bytes
}

fn unpack_lanes<T: LaneBytes>(bytes: &[u8]) -> Vec<T> {
    bytes.chunks_exact(T::WIDTH).map(T::read_le).collect()
}

#[test]
fn packed_integer_14_ops_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as BinOp, PackedIntegerUnaryOperation as UnOp,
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
    let combine = |lane_op: fn(u8, u8) -> u8| -> [u8; 16] {
        std::array::from_fn(|index| lane_op(left[index], right[index]))
    };
    let expected_shuf: [u8; 16] =
        std::array::from_fn(|index| left.get(usize::from(right[index])).copied().unwrap_or(0));
    let expected_unpack_lo: [u8; 16] = std::array::from_fn(|index| {
        if index < 8 {
            left[index]
        } else {
            right[index - 8]
        }
    });
    let expected_unpack_hi: [u8; 16] = std::array::from_fn(|index| {
        if index < 8 {
            left[index + 8]
        } else {
            right[index]
        }
    });

    for (operation, expected) in [
        (
            BinOp::BitOrU8x16,
            combine(|left_byte, right_byte| left_byte | right_byte),
        ),
        (
            BinOp::BitAndU8x16,
            combine(|left_byte, right_byte| left_byte & right_byte),
        ),
        (
            BinOp::BitAndNotU8x16,
            combine(|left_byte, right_byte| (!left_byte) & right_byte),
        ),
        (BinOp::WrappingAddU8x16, combine(u8::wrapping_add)),
        (
            BinOp::CmpEqU8x16,
            combine(|left_byte, right_byte| if left_byte == right_byte { 0xff } else { 0 }),
        ),
        (BinOp::ShuffleBytesU8x16, expected_shuf),
        (BinOp::UnpackLowQuadwordsU8x16, expected_unpack_lo),
        (BinOp::UnpackHighQuadwordsU8x16, expected_unpack_hi),
    ] {
        assert_eq!(
            run_binary_16(operation, left, right),
            expected,
            "PackedIntegerBinary {operation:?}"
        );
    }

    // Unary copy/cast ops (4)
    for operation in [
        UnOp::CastU16x8ToI16x8,
        UnOp::CastI16x8ToU16x8,
        UnOp::LoadLeU16x8,
        UnOp::StoreLeU16x8,
    ] {
        assert_eq!(
            run_unary_16(operation, left),
            left,
            "PackedIntegerUnary {operation:?}"
        );
    }

    // ShiftRightLogicalI16x8 { count } (counts 0, 4, 15)
    let left_u16: [u16; 8] = unpack_16(left);
    for count in [0u8, 4, 15] {
        assert_eq!(
            unpack_16::<u16, 8>(run_unary_16(UnOp::ShiftRightLogicalI16x8 { count }, left)),
            left_u16.map(|lane| lane >> count),
            "ShiftRightLogicalI16x8 {{ count: {count} }}"
        );
    }

    // MovemaskU8x16 -> 4-byte LE u32 in result slot
    let expected_mask = left
        .iter()
        .enumerate()
        .fold(0u32, |mask, (lane_index, &byte)| {
            mask | (u32::from((byte & 0x80) != 0) << lane_index)
        });
    assert_eq!(
        unpack_16::<u32, 4>(run_unary_16(UnOp::MovemaskU8x16, left))[0],
        expected_mask,
        "MovemaskU8x16"
    );

    // Negative twin: ShiftRightLogicalI16x8 with out-of-range count >= 16 fails closed.
    let mut bad_selector = selector();
    bad_selector.set_locals([(place_id(1), 0), (place_id(3), 2)]);
    assert!(
        bad_selector
            .packed_integer_unary(
                place_id(3),
                UnOp::ShiftRightLogicalI16x8 { count: 16 },
                &packed_argument(1),
            )
            .is_err()
    );
}

#[test]
fn runtime_helpers_deduplicate_and_preserve_allocatable_registers() {
    use super::super::{AlphaRuntimeHelper, collect_used_helpers, runtime_helpers_code};
    use super::integer::BitwiseOp;
    use legalized_operations::LegalizedExactIntegerOperator as Operator;

    let mut sel = selector();
    let u64_ty = unsigned_integer(64);
    // Emit ten repeated bitwise XORs and unsigned 64-bit divisions; each helper
    // should be called inline and emitted only once in the shared runtime tail.
    sel.bitwise(
        BitwiseOp::Xor,
        u64_ty,
        value_id(3),
        value_id(1),
        value_id(2),
    )
    .unwrap();
    for _ in 0..9 {
        sel.bitwise(
            BitwiseOp::Xor,
            u64_ty,
            value_id(3),
            value_id(3),
            value_id(2),
        )
        .unwrap();
    }
    sel.arithmetic(
        Operator::Divide,
        false,
        u64_ty,
        value_id(4),
        value_id(3),
        value_id(2),
    )
    .unwrap();
    sel.arithmetic(
        Operator::Divide,
        false,
        u64_ty,
        value_id(4),
        value_id(4),
        value_id(2),
    )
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
    let entry_block = block_id(1);
    for inst in &sel.code {
        if matches!(inst, Instruction::Call(Label::RuntimeHelper(_))) {
            let block = super::operands::block(entry_block, Vec::new(), std::slice::from_ref(inst));
            assert!(
                block.instructions.is_empty(),
                "RuntimeHelper call must not clobber R16..R31"
            );
        }
    }
    let fn_call = [Instruction::Call(Label::Function(machine_id(1)))];
    let fn_block = super::operands::block(entry_block, Vec::new(), &fn_call);
    assert_eq!(fn_block.instructions.len(), 1);
    assert!(fn_block.instructions[0].call);

    // 10 XORs with `divisor` cancel back to `dividend`, then divide twice by `divisor`.
    let (dividend, divisor) = (0xfeed_face_cafe_babe_u64, 0x1000_u64);
    let got = eval_selected(
        &sel.code,
        &[
            (value_id(1), dividend),
            (value_id(2), divisor),
            (value_id(3), 0),
        ],
        value_id(4),
    )
    .unwrap();
    assert_eq!(got, (dividend / divisor) / divisor);
}

#[test]
fn alpha_o1_constant_shifts_and_bitwise_imm_fast_paths() {
    use super::integer::BitwiseOp;

    let (u64_int, i64_int, u8_int) = (
        unsigned_integer(64),
        signed_integer(64),
        unsigned_integer(8),
    );
    let calls_any_helper = |code: &[Instruction], forbidden: &[AlphaRuntimeHelper]| {
        code.iter().any(|instruction| {
            if let Instruction::Call(Label::RuntimeHelper(helper)) = instruction {
                forbidden.contains(helper)
            } else {
                false
            }
        })
    };

    // 1. Constant shifts (SHL, SHR_U, SHR_S across 0, 1, 7, 62, 63) emit zero shift helpers.
    #[rustfmt::skip]
    let shift_cases: &[(u64, bool, bool, u64, u64)] = &[
        (0, false, false, 0x1234_5678, 0x1234_5678),
        (7, false, false, 0x0123_4567_89ab_cdef, 0x0123_4567_89ab_cdef << 7),
        (63, false, false, 1, 1 << 63),
        (1, true, false, u64::MAX, u64::MAX >> 1),
        (7, true, false, 0x8000_0000_0000_0080, 0x8000_0000_0000_0080 >> 7),
        (62, true, false, 0xc000_0000_0000_0000, 3),
        (63, true, false, 0x8000_0000_0000_0000, 1),
        (63, true, false, 0x7fff_ffff_ffff_ffff, 0),
        (1, true, true, i64::MIN as u64, (i64::MIN >> 1) as u64),
        (1, true, true, (-3i64) as u64, (-2i64) as u64),
        (7, true, true, (-1i64) as u64, (-1i64) as u64),
        (62, true, true, i64::MIN as u64, (-2i64) as u64),
        (63, true, true, i64::MIN as u64, (-1i64) as u64),
        (63, true, true, i64::MAX as u64, 0),
    ];
    for &(shift_amount, right, signed, input, expected) in shift_cases {
        let constants = [(value_id(2), shift_amount)];
        let mut sel = selector();
        sel.known_constants = &constants;
        let value_type = if signed { i64_int } else { u64_int };
        sel.shift(
            right,
            true,
            value_type,
            false,
            value_id(3),
            value_id(1),
            value_id(2),
        )
        .unwrap();
        assert!(
            !calls_any_helper(
                &sel.code,
                &[
                    AlphaRuntimeHelper::ShiftLeft64,
                    AlphaRuntimeHelper::ShiftRightU64,
                    AlphaRuntimeHelper::ShiftRightI64,
                ]
            ),
            "constant shift ({shift_amount}, right={right}, signed={signed}) must not call shift helper"
        );
        assert_eq!(
            eval_selected(
                &sel.code,
                &[(value_id(1), input), (value_id(2), shift_amount)],
                value_id(3)
            )
            .unwrap(),
            expected
        );
    }

    // 2. Constant-mask bitwise ops (AND 0 / !0 / 2^k-1, OR 0 / !0, XOR 0 / !0) emit zero bitwise helpers.
    let sample = 0xfedc_ba98_7654_3210u64;
    #[rustfmt::skip]
    let bitwise_cases: &[(BitwiseOp, u64, u64)] = &[
        (BitwiseOp::And, 0, 0),
        (BitwiseOp::And, u64::MAX, sample),
        (BitwiseOp::And, 0xff, sample & 0xff),
        (BitwiseOp::And, 0xffff_ffff, sample & 0xffff_ffff),
        (BitwiseOp::And, (1u64 << 63) - 1, sample & ((1u64 << 63) - 1)),
        (BitwiseOp::Or, 0, sample),
        (BitwiseOp::Or, u64::MAX, u64::MAX),
        (BitwiseOp::Xor, 0, sample),
        (BitwiseOp::Xor, u64::MAX, !sample),
    ];
    for &(operation, mask, expected) in bitwise_cases {
        let constants = [(value_id(2), mask)];
        let mut sel = selector();
        sel.known_constants = &constants;
        sel.bitwise(operation, u64_int, value_id(3), value_id(1), value_id(2))
            .unwrap();
        assert!(
            !calls_any_helper(
                &sel.code,
                &[
                    AlphaRuntimeHelper::BitwiseAnd,
                    AlphaRuntimeHelper::BitwiseOr,
                    AlphaRuntimeHelper::BitwiseXor,
                ]
            ),
            "constant bitwise ({operation:?}, mask={mask:#x}) must not call bitwise helper"
        );
        assert_eq!(
            eval_selected(
                &sel.code,
                &[(value_id(1), sample), (value_id(2), mask)],
                value_id(3)
            )
            .unwrap(),
            expected
        );
    }

    // 3. Narrow LeadingZeros (u8) uses O(1) constant left shift instead of ShiftLeft64 helper.
    let mut sel = selector();
    sel.bit_op(
        semantic_vocabulary::ScalarBitOperation::LeadingZeros,
        u8_int,
        value_id(2),
        value_id(1),
    )
    .unwrap();
    assert!(!calls_any_helper(
        &sel.code,
        &[AlphaRuntimeHelper::ShiftLeft64]
    ));
    for (input, expected) in [(0x08u64, 4u64), (0x00, 8)] {
        assert_eq!(
            eval_selected(&sel.code, &[(value_id(1), input)], value_id(2)).unwrap(),
            expected
        );
    }

    // 4. CountOnes (Popcnt64) emits and links the Popcnt64 runtime helper and executes bit-exact.
    let mut population_count_selector = selector();
    population_count_selector
        .bit_op(
            semantic_vocabulary::ScalarBitOperation::CountOnes,
            u64_int,
            value_id(2),
            value_id(1),
        )
        .unwrap();
    for &(input, expected) in &[
        (0u64, 0u64),
        (1, 1),
        (1 << 63, 1),
        (0x5555_5555_5555_5555, 32),
        (
            0xf00d_cafe_babe_1234,
            u64::from(0xf00d_cafe_babe_1234u64.count_ones()),
        ),
        (u64::MAX, 64),
    ] {
        assert_eq!(
            eval_selected(
                &population_count_selector.code,
                &[(value_id(1), input)],
                value_id(2)
            )
            .unwrap(),
            expected
        );
    }

    // 5. Algebraic identities and u64 power-of-two div/rem bypass DivU64/RemU64 helpers.
    #[rustfmt::skip]
    let div_cases: &[(u64, u64)] = &[
        (1, u64::MAX),
        (2, u64::MAX),
        (8, 0x8000_0000_0000_0017),
        (256, 0xfedc_ba98_7654_3210),
        (1 << 63, u64::MAX),
        (1 << 63, 1 << 63),
        (1 << 63, (1 << 63) - 1),
    ];
    for &(divisor, input) in div_cases {
        let constants = [(value_id(2), divisor)];
        for operation in [Operator::Divide, Operator::Remainder] {
            let mut sel = selector();
            sel.known_constants = &constants;
            sel.arithmetic(
                operation,
                true,
                u64_int,
                value_id(3),
                value_id(1),
                value_id(2),
            )
            .unwrap();
            assert!(!calls_any_helper(
                &sel.code,
                &[AlphaRuntimeHelper::DivU64, AlphaRuntimeHelper::RemU64]
            ));
            let expected = if operation == Operator::Divide {
                input / divisor
            } else {
                input % divisor
            };
            assert_eq!(
                eval_selected(
                    &sel.code,
                    &[(value_id(1), input), (value_id(2), divisor)],
                    value_id(3)
                )
                .unwrap(),
                expected
            );
        }
    }
}

#[test]
fn wide_128_bit_saturating_arithmetic_executes_signed_and_unsigned() {
    use legalized_operations::LegalizedSaturatingOperator as SatOp;
    use semantic_vocabulary::IntegerValue;

    let obligation = obligation_id(1);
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
    let run_sat =
        |operation: SatOp, signed: bool, left: IntegerValue, right: IntegerValue| -> u128 {
            let integer_type = if signed {
                signed_integer(128)
            } else {
                unsigned_integer(128)
            };
            let mut sel = selector();
            sel.set_wide_values([(value_id(1), 0), (value_id(2), 2), (value_id(3), 4)]);
            sel.wide_constant(value_id(1), left).unwrap();
            sel.wide_constant(value_id(2), right).unwrap();
            sel.wide_saturating_binary(
                operation,
                integer_type,
                value_id(3),
                value_id(1),
                value_id(2),
            )
            .unwrap();
            eval_wide_slot(&sel.code, &[], 4, 6)
        };
    let run_sat_u128 = |operation, left, right| {
        run_sat(
            operation,
            false,
            IntegerValue::Unsigned(left),
            IntegerValue::Unsigned(right),
        )
    };
    let run_sat_i128 = |operation, left, right| {
        run_sat(
            operation,
            true,
            IntegerValue::Signed(left),
            IntegerValue::Signed(right),
        ) as i128
    };

    // i128 saturating add & sub.
    #[rustfmt::skip]
    let i128_add_sub: &[(i128, i128)] = &[
        (i128::MAX, 1), (i128::MAX, i128::MAX), (i128::MIN, -1), (i128::MIN, i128::MIN),
        (i128::MAX, -1), (i128::MIN, 1), (1i128 << 63, 1i128 << 63), (-42, 100),
    ];
    for &(left, right) in i128_add_sub {
        assert_eq!(
            run_sat_i128(SatOp::Add, left, right),
            left.saturating_add(right),
            "i128 sat add {left} + {right}"
        );
        assert_eq!(
            run_sat_i128(SatOp::Subtract, left, right),
            left.saturating_sub(right),
            "i128 sat sub {left} - {right}"
        );
    }

    // u128 saturating mul.
    #[rustfmt::skip]
    let u128_mul: &[(u128, u128)] = &[
        (0, u128::MAX), (1, u128::MAX), (2, u128::MAX), (1u128 << 64, 1u128 << 64),
        (1u128 << 64, u128::from(u64::MAX)), (1u128 << 65, (1u128 << 63) - 1),
        (1u128 << 65, 1u128 << 63), (u128::from(u64::MAX), u128::from(u64::MAX)),
    ];
    for &(left, right) in u128_mul {
        assert_eq!(
            run_sat_u128(SatOp::Multiply, left, right),
            left.saturating_mul(right),
            "u128 sat mul {left} * {right}"
        );
    }

    // i128 saturating mul.
    #[rustfmt::skip]
    let i128_mul: &[(i128, i128)] = &[
        (0, i128::MIN), (1, i128::MIN), (-1, i128::MIN), (2, i128::MIN), (-2, i128::MIN),
        (2, i128::MAX), (-2, i128::MAX), (-3, 7), (-3, -7),
        (1i128 << 63, 1i128 << 64), (-(1i128 << 63), 1i128 << 64), ((1i128 << 63) - 1, 1i128 << 64),
    ];
    for &(left, right) in i128_mul {
        assert_eq!(
            run_sat_i128(SatOp::Multiply, left, right),
            left.saturating_mul(right),
            "i128 sat mul {left} * {right}"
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

    // 1. 128-bit -> 256-bit ConcatPair, 256-bit Bitcast, LowHalf, HighHalf.
    {
        let mut sel = selector();
        sel.set_locals([
            (place_id(1), 0),
            (place_id(2), 2),
            (place_id(3), 4),
            (place_id(4), 8),
            (place_id(5), 12),
            (place_id(6), 14),
        ]);
        let left = [0x1122_3344_5566_7788u64, 0x99aa_bbcc_ddee_ff00];
        let right = [0x0102_0304_0506_0708u64, 0xf0e0_d0c0_b0a0_9080];
        write_local_words(&mut sel, place_id(1), &left);
        write_local_words(&mut sel, place_id(2), &right);
        sel.packed_integer_binary(
            place_id(3),
            BinOp::ConcatPairU8x16ToU8x32,
            &packed_argument(1),
            &packed_argument(2),
        )
        .unwrap();
        sel.packed_integer_unary(place_id(4), UnOp::BitcastU8x32ToI16x16, &packed_argument(3))
            .unwrap();
        sel.packed_integer_unary(place_id(5), UnOp::LowHalfI16x16, &packed_argument(4))
            .unwrap();
        sel.packed_integer_unary(place_id(6), UnOp::HighHalfI16x16, &packed_argument(4))
            .unwrap();
        assert_eq!(
            read_local_words(&sel.code, 4, 4, 16),
            vec![left[0], left[1], right[0], right[1]]
        );
        assert_eq!(read_local_words(&sel.code, 12, 2, 16), left.to_vec());
        assert_eq!(read_local_words(&sel.code, 14, 2, 16), right.to_vec());
    }

    // 2. 256-bit & 512-bit bitwise ops (BitXorU8x32, BitAndNotI16x16, BitOrI64x8).
    {
        #[rustfmt::skip]
        let left_words = [
            0xf0f0_f0f0_f0f0_f0f0u64, 0x0f0f_0f0f_0f0f_0f0f, 0xaaaa_aaaa_aaaa_aaaa, 0x5555_5555_5555_5555,
            0x1234_5678_9abc_def0, 0xfedc_ba98_7654_3210, 0x00ff_00ff_00ff_00ff, 0xff00_ff00_ff00_ff00,
        ];
        #[rustfmt::skip]
        let right_words = [
            0x00ff_00ff_00ff_00ffu64, 0xff00_ff00_ff00_ff00, 0x0f0f_0f0f_0f0f_0f0f, 0xf0f0_f0f0_f0f0_f0f0,
            0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0xaaaa_bbbb_cccc_dddd, 0xeeee_ffff_0000_1111,
        ];
        for (operation, word_count, word_op) in [
            (
                BinOp::BitXorU8x32,
                4usize,
                (|left_word, right_word| left_word ^ right_word) as fn(u64, u64) -> u64,
            ),
            (BinOp::BitAndNotI16x16, 4, |left_word, right_word| {
                (!left_word) & right_word
            }),
            (BinOp::BitOrI64x8, 8, |left_word, right_word| {
                left_word | right_word
            }),
        ] {
            let mut sel = selector();
            sel.set_locals([(place_id(1), 0), (place_id(2), 8), (place_id(3), 16)]);
            write_local_words(&mut sel, place_id(1), &left_words);
            write_local_words(&mut sel, place_id(2), &right_words);
            sel.packed_integer_binary(
                place_id(3),
                operation,
                &packed_argument(1),
                &packed_argument(2),
            )
            .unwrap();
            let expected: Vec<u64> = (0..word_count)
                .map(|index| word_op(left_words[index], right_words[index]))
                .collect();
            assert_eq!(read_local_words(&sel.code, 16, word_count, 24), expected);
        }
    }

    // 3. UnpackLowQuadwordsU32x4 / UnpackHighQuadwordsI32x4 + CastU64x2ToU8x16.
    {
        let mut sel = selector();
        sel.set_locals([
            (place_id(1), 0),
            (place_id(2), 2),
            (place_id(3), 4),
            (place_id(4), 6),
        ]);
        write_local_words(&mut sel, place_id(1), &[0x1111u64, 0x2222]);
        write_local_words(&mut sel, place_id(2), &[0x3333u64, 0x4444]);
        sel.packed_integer_binary(
            place_id(3),
            BinOp::UnpackLowQuadwordsU32x4,
            &packed_argument(1),
            &packed_argument(2),
        )
        .unwrap();
        sel.packed_integer_unary(place_id(4), UnOp::CastU64x2ToU8x16, &packed_argument(3))
            .unwrap();
        assert_eq!(
            read_local_words(&sel.code, 6, 2, 8),
            vec![0x1111u64, 0x3333]
        );
    }
}

#[test]
fn packed_integer_lane_binary_ops_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::PackedIntegerBinaryOperation as BinOp;

    // 1. SaturatingAddI8x16, SaturatingSubU8x16, AvgU8x16.
    let left_u8: [u8; 16] = [
        120, 200, 128, 10, 0, 255, 1, 2, 127, 128, 50, 200, 3, 4, 5, 6,
    ];
    let right_u8: [u8; 16] = [20, 200, 128, 30, 1, 1, 2, 1, 1, 255, 60, 100, 3, 5, 4, 6];
    assert_eq!(
        run_binary_16(BinOp::SaturatingAddI8x16, left_u8, right_u8),
        std::array::from_fn(
            |index| (left_u8[index] as i8).saturating_add(right_u8[index] as i8) as u8
        )
    );
    assert_eq!(
        run_binary_16(BinOp::SaturatingSubU8x16, left_u8, right_u8),
        std::array::from_fn(|index| left_u8[index].saturating_sub(right_u8[index]))
    );
    assert_eq!(
        run_binary_16(BinOp::AvgU8x16, left_u8, right_u8),
        std::array::from_fn(
            |index| ((u16::from(left_u8[index]) + u16::from(right_u8[index]) + 1) >> 1) as u8
        )
    );

    // 2. 16-bit lanes: WrappingMulI16x8, SaturatingAddI16x8, AbsDiffI16x8, CmpGeU16x8, MinI16x8, MaxU16x8.
    let left_i16: [i16; 8] = [30000, -30000, 0, 100, -5, 32767, -32768, 42];
    let right_i16: [i16; 8] = [10000, -10000, 0, -50, 5, 1, -1, 42];
    let (left_i16_bytes, right_i16_bytes) = (pack_16(left_i16), pack_16(right_i16));
    for (operation, lane_op) in [
        (
            BinOp::WrappingMulI16x8,
            i16::wrapping_mul as fn(i16, i16) -> i16,
        ),
        (BinOp::SaturatingAddI16x8, i16::saturating_add),
        (BinOp::MinI16x8, i16::min),
    ] {
        assert_eq!(
            unpack_16::<i16, 8>(run_binary_16(operation, left_i16_bytes, right_i16_bytes)),
            std::array::from_fn(|index| lane_op(left_i16[index], right_i16[index]))
        );
    }
    for (operation, lane_op) in [
        (
            BinOp::AbsDiffI16x8,
            (|left, right| (i32::from(left) - i32::from(right)).unsigned_abs() as u16)
                as fn(i16, i16) -> u16,
        ),
        (BinOp::CmpGeU16x8, |left, right| {
            if (left as u16) >= (right as u16) {
                u16::MAX
            } else {
                0
            }
        }),
        (BinOp::MaxU16x8, |left, right| {
            (left as u16).max(right as u16)
        }),
    ] {
        assert_eq!(
            unpack_16::<u16, 8>(run_binary_16(operation, left_i16_bytes, right_i16_bytes)),
            std::array::from_fn(|index| lane_op(left_i16[index], right_i16[index]))
        );
    }

    // 3. 32-bit & 64-bit lanes: WrappingSubI32x4, CmpGtI32x4, WrappingAddU64x2, CmpGtI64x2.
    let left_i32: [i32; 4] = [i32::MIN, i32::MAX, -10, 42];
    let right_i32: [i32; 4] = [1, -1, -20, 42];
    let (left_i32_bytes, right_i32_bytes) = (pack_16(left_i32), pack_16(right_i32));
    assert_eq!(
        unpack_16::<i32, 4>(run_binary_16(
            BinOp::WrappingSubI32x4,
            left_i32_bytes,
            right_i32_bytes
        )),
        std::array::from_fn(|index| left_i32[index].wrapping_sub(right_i32[index]))
    );
    assert_eq!(
        unpack_16::<i32, 4>(run_binary_16(
            BinOp::CmpGtI32x4,
            left_i32_bytes,
            right_i32_bytes
        )),
        std::array::from_fn(|index| if left_i32[index] > right_i32[index] {
            -1
        } else {
            0
        })
    );
    let (left_i64, right_i64): ([i64; 2], [i64; 2]) =
        (unpack_16(left_i32_bytes), unpack_16(right_i32_bytes));
    assert_eq!(
        unpack_16::<i64, 2>(run_binary_16(
            BinOp::CmpGtI64x2,
            left_i32_bytes,
            right_i32_bytes
        )),
        std::array::from_fn(|index| if left_i64[index] > right_i64[index] {
            -1
        } else {
            0
        })
    );
}

#[test]
fn packed_integer_unary_movemask_abs_shifts_and_reduce_execute_on_alpha_vm() {
    use semantic_vocabulary::PackedIntegerUnaryOperation as UnOp;

    // 1. MovemaskU32x4 and MovemaskU64x2.
    let lanes32: [i32; 4] = [-1, 0, i32::MIN, 42];
    let u32_bytes = pack_16(lanes32);
    assert_eq!(
        unpack_16::<u32, 4>(run_unary_16(UnOp::MovemaskU32x4, u32_bytes))[0],
        0b0101
    );
    assert_eq!(
        unpack_16::<u32, 4>(run_unary_16(UnOp::MovemaskU64x2, u32_bytes))[0],
        0b00
    );

    // 2. AbsI16x8, ShiftRightArithmeticI16x8, ShiftLeftI16x8.
    let lanes16: [i16; 8] = [-1, -2, -3, -32768, 0, 1, 7, 32767];
    let i16_bytes = pack_16(lanes16);
    for (operation, expected) in [
        (UnOp::AbsI16x8, lanes16.map(i16::wrapping_abs)),
        (
            UnOp::ShiftRightArithmeticI16x8 { count: 1 },
            lanes16.map(|lane| lane >> 1),
        ),
        (
            UnOp::ShiftLeftI16x8 { count: 3 },
            lanes16.map(|lane| lane.wrapping_shl(3)),
        ),
    ] {
        assert_eq!(
            unpack_16::<i16, 8>(run_unary_16(operation, i16_bytes)),
            expected
        );
    }

    // 3. ShiftLeftU64x2 and ShiftRightLogicalU64x2.
    let lanes64: [u64; 2] = [0x8000_0000_0000_0001u64, 0x0123_4567_89ab_cdef];
    let u64_bytes = pack_16(lanes64);
    assert_eq!(
        unpack_16::<u64, 2>(run_unary_16(UnOp::ShiftLeftU64x2 { count: 5 }, u64_bytes)),
        lanes64.map(|lane| lane << 5)
    );
    assert_eq!(
        unpack_16::<u64, 2>(run_unary_16(
            UnOp::ShiftRightLogicalU64x2 { count: 5 },
            u64_bytes
        )),
        lanes64.map(|lane| lane >> 5)
    );

    // 4. ReduceAddI16x8, ReduceMinI16x8, ReduceMaxU16x8, ReduceMinI32x4, ReduceMaxU32x4.
    assert_eq!(
        unpack_16::<i16, 8>(run_unary_16(UnOp::ReduceAddI16x8, i16_bytes))[0],
        lanes16.into_iter().fold(0i16, i16::wrapping_add)
    );
    assert_eq!(
        unpack_16::<i16, 8>(run_unary_16(UnOp::ReduceMinI16x8, i16_bytes))[0],
        lanes16.into_iter().min().unwrap()
    );
    assert_eq!(
        unpack_16::<u16, 8>(run_unary_16(UnOp::ReduceMaxU16x8, i16_bytes))[0],
        lanes16.into_iter().map(|lane| lane as u16).max().unwrap()
    );
    assert_eq!(
        unpack_16::<i32, 4>(run_unary_16(UnOp::ReduceMinI32x4, u32_bytes))[0],
        i32::MIN
    );
    assert_eq!(
        unpack_16::<u32, 4>(run_unary_16(UnOp::ReduceMaxU32x4, u32_bytes))[0],
        u32::MAX
    );
}

#[test]
fn packed_integer_unpack_widen_narrow_and_byte_shifts_execute_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as BinOp, PackedIntegerUnaryOperation as UnOp,
    };

    // 1. WidenU8x4ToI16x8, WidenHighI16x8ToI32x4, NarrowI16x8ToU8x8Saturating.
    let source_u8: [u8; 16] = [10, 200, 3, 255, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    assert_eq!(
        unpack_16::<i16, 8>(run_unary_16(UnOp::WidenU8x4ToI16x8, source_u8)),
        [10, 200, 3, 255, 0, 0, 0, 0]
    );
    let source_i16: [i16; 8] = [-50, 0, 100, 300, -1, 127, 256, 32767];
    let source_i16_bytes = pack_16(source_i16);
    assert_eq!(
        &run_unary_16(UnOp::NarrowI16x8ToU8x8Saturating, source_i16_bytes)[0..8],
        &[0, 0, 100, 255, 0, 127, 255, 255]
    );
    assert_eq!(
        unpack_16::<i32, 4>(run_unary_16(UnOp::WidenHighI16x8ToI32x4, source_i16_bytes)),
        std::array::from_fn(|lane_index| i32::from(source_i16[4 + lane_index]))
    );

    // 2. ShiftLeftBytesU8x16 and ShiftRightBytesU8x16.
    let shl3 = run_unary_16(UnOp::ShiftLeftBytesU8x16 { count: 3 }, source_u8);
    assert_eq!(
        (&shl3[0..3], &shl3[3..16]),
        (&[0, 0, 0][..], &source_u8[0..13])
    );
    let shr5 = run_unary_16(UnOp::ShiftRightBytesU8x16 { count: 5 }, source_u8);
    assert_eq!(
        (&shr5[0..11], &shr5[11..16]),
        (&source_u8[5..16], &[0, 0, 0, 0, 0][..])
    );

    // 3. UnpackLowBytesU8x16, UnpackHighWordsU8x16, ConcatU8x8.
    let left: [u8; 16] = std::array::from_fn(|index| index as u8);
    let right: [u8; 16] = std::array::from_fn(|index| 100 + index as u8);
    assert_eq!(
        run_binary_16(BinOp::UnpackLowBytesU8x16, left, right),
        [
            0, 100, 1, 101, 2, 102, 3, 103, 4, 104, 5, 105, 6, 106, 7, 107
        ]
    );
    assert_eq!(
        run_binary_16(BinOp::UnpackHighWordsU8x16, left, right),
        [
            8, 9, 108, 109, 10, 11, 110, 111, 12, 13, 112, 113, 14, 15, 114, 115
        ]
    );
    let concat = run_binary_16(BinOp::ConcatU8x8, left, right);
    assert_eq!((&concat[0..8], &concat[8..16]), (&left[0..8], &right[0..8]));
}

#[test]
fn packed_integer_mul_high_pack_narrow_and_widen_arith_execute_on_alpha_vm() {
    use semantic_vocabulary::PackedIntegerBinaryOperation as BinOp;

    // 1. MulHighI16x8, MulHighU16x8, MulHighRoundScaleI16x8 (incl. MIN * MIN -> MAX), SubHalvingU16x8.
    let left_i16: [i16; 8] = [-32768, 32767, -1000, 1000, -1, 0, 16384, -16384];
    let right_i16: [i16; 8] = [-32768, 32767, 2000, -2000, 1, 500, 16384, 16384];
    let (left_i16_bytes, right_i16_bytes) = (pack_16(left_i16), pack_16(right_i16));
    assert_eq!(
        unpack_16::<i16, 8>(run_binary_16(
            BinOp::MulHighI16x8,
            left_i16_bytes,
            right_i16_bytes
        )),
        std::array::from_fn(
            |index| ((i32::from(left_i16[index]) * i32::from(right_i16[index])) >> 16) as i16
        )
    );
    assert_eq!(
        unpack_16::<u16, 8>(run_binary_16(
            BinOp::MulHighU16x8,
            left_i16_bytes,
            right_i16_bytes
        )),
        std::array::from_fn(|index| ((u32::from(left_i16[index] as u16)
            * u32::from(right_i16[index] as u16))
            >> 16) as u16)
    );
    assert_eq!(
        unpack_16::<i16, 8>(run_binary_16(
            BinOp::MulHighRoundScaleI16x8,
            left_i16_bytes,
            right_i16_bytes
        )),
        std::array::from_fn(|index| {
            ((((i32::from(left_i16[index]) * i32::from(right_i16[index])) >> 14) + 1) >> 1)
                .clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16
        })
    );
    assert_eq!(
        unpack_16::<u16, 8>(run_binary_16(
            BinOp::SubHalvingU16x8,
            left_i16_bytes,
            right_i16_bytes
        )),
        std::array::from_fn(|index| ((i32::from(left_i16[index] as u16)
            - i32::from(right_i16[index] as u16))
            >> 1) as u16)
    );
    assert_eq!(
        unpack_16::<i32, 4>(run_binary_16(
            BinOp::MulAddWordsToI32x4,
            left_i16_bytes,
            right_i16_bytes
        )),
        std::array::from_fn(|index| {
            i32::from(left_i16[2 * index]) * i32::from(right_i16[2 * index])
                + i32::from(left_i16[2 * index + 1]) * i32::from(right_i16[2 * index + 1])
        })
    );

    // 2. PackI32x4PairToI16x8Saturating, NarrowPairI16x8ToU8x16Saturating, WidenAddHighU8x16ToI16x8, WidenMulU8x8ToU16x8.
    let left_i32: [i32; 4] = [i32::MIN, i32::MAX, -100, 100];
    let right_i32: [i32; 4] = [40000, -40000, 0, 32767];
    assert_eq!(
        unpack_16::<i16, 8>(run_binary_16(
            BinOp::PackI32x4PairToI16x8Saturating,
            pack_16(left_i32),
            pack_16(right_i32)
        )),
        [i16::MIN, i16::MAX, -100, 100, i16::MAX, i16::MIN, 0, 32767]
    );
    assert_eq!(
        run_binary_16(
            BinOp::NarrowPairI16x8ToU8x16Saturating,
            left_i16_bytes,
            right_i16_bytes
        ),
        std::array::from_fn(|index| {
            let lane = if index < 8 {
                left_i16[index]
            } else {
                right_i16[index - 8]
            };
            lane.clamp(0, 255) as u8
        })
    );
    let left_u8: [u8; 16] = [
        1, 2, 3, 4, 5, 6, 7, 8, 200, 201, 202, 203, 204, 205, 206, 207,
    ];
    let right_u8: [u8; 16] = [
        10, 20, 30, 40, 50, 60, 70, 80, 100, 100, 100, 100, 100, 100, 100, 100,
    ];
    assert_eq!(
        unpack_16::<i16, 8>(run_binary_16(
            BinOp::WidenAddHighU8x16ToI16x8,
            left_u8,
            right_u8
        )),
        std::array::from_fn(|index| i16::from(left_u8[8 + index]) + i16::from(right_u8[8 + index]))
    );
    assert_eq!(
        unpack_16::<u16, 8>(run_binary_16(BinOp::WidenMulU8x8ToU16x8, left_u8, right_u8)),
        std::array::from_fn(|index| u16::from(left_u8[index]) * u16::from(right_u8[index]))
    );
}

#[test]
fn packed_integer_rounding_shift_shuffle_dot_and_mul_add_bytes_execute_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as BinOp, PackedIntegerUnaryOperation as UnOp,
    };

    // 1. ShuffleU32x4 and RoundingShiftRightArithmeticI32x4.
    let lanes32: [i32; 4] = [10, -7, 100, -100];
    let bytes32 = pack_16(lanes32);
    // control = 0b00_01_10_11 -> [3, 2, 1, 0] (reverse lanes).
    assert_eq!(
        unpack_16::<i32, 4>(run_unary_16(
            UnOp::ShuffleU32x4 {
                control: 0b00_01_10_11
            },
            bytes32
        )),
        [lanes32[3], lanes32[2], lanes32[1], lanes32[0]]
    );
    assert_eq!(
        unpack_16::<i32, 4>(run_unary_16(
            UnOp::RoundingShiftRightArithmeticI32x4 { count: 2 },
            bytes32
        )),
        lanes32.map(|lane| ((i64::from(lane) + 2) >> 2) as i32)
    );

    // 2. WidenDupU8x4ToI16x8 and RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating.
    let source_u8: [u8; 16] = [11, 22, 33, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    assert_eq!(
        unpack_16::<i16, 8>(run_unary_16(UnOp::WidenDupU8x4ToI16x8, source_u8)),
        [11, 11, 22, 22, 33, 33, 44, 44]
    );
    let lanes16: [i16; 8] = [-10, 0, 3, 5, 1020, 2000, -1, 512];
    let rounding_narrow = run_unary_16(
        UnOp::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count: 2 },
        pack_16(lanes16),
    );
    assert_eq!(
        &rounding_narrow[0..8],
        &lanes16.map(|lane| ((i32::from(lane) + 2) >> 2).clamp(0, 255) as u8)
    );

    // 3. UdotU8x16ToU32x4 and MulAddBytesU8x16I8x16SaturatingToI16x8.
    let unsigned_left: [u8; 16] = [255, 255, 1, 2, 3, 4, 5, 6, 10, 20, 30, 40, 255, 255, 0, 1];
    let signed_right: [u8; 16] = [127, 127, 255, 2, 1, 1, 1, 1, 2, 3, 4, 5, 128, 128, 10, 20];
    assert_eq!(
        unpack_16::<u32, 4>(run_binary_16(
            BinOp::UdotU8x16ToU32x4,
            unsigned_left,
            signed_right
        )),
        std::array::from_fn(|group| {
            (0..4)
                .map(|offset| {
                    u32::from(unsigned_left[4 * group + offset])
                        * u32::from(signed_right[4 * group + offset])
                })
                .sum()
        })
    );
    assert_eq!(
        unpack_16::<i16, 8>(run_binary_16(
            BinOp::MulAddBytesU8x16I8x16SaturatingToI16x8,
            unsigned_left,
            signed_right
        )),
        std::array::from_fn(|lane| {
            let sum = i32::from(unsigned_left[2 * lane]) * i32::from(signed_right[2 * lane] as i8)
                + i32::from(unsigned_left[2 * lane + 1])
                    * i32::from(signed_right[2 * lane + 1] as i8);
            sum.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16
        })
    );
}

#[test]
fn packed_integer_final_13_ops_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedIntegerBinaryOperation as BinOp, PackedIntegerUnaryOperation as UnOp,
    };

    // 1. Deinterleave3U8x16 followed by Interleave3U8x16 round-trips 48 bytes.
    {
        let mut sel = selector();
        sel.set_locals([(place_id(1), 0), (place_id(2), 6), (place_id(3), 12)]);
        let input: [u8; 48] = std::array::from_fn(|index| (index * 3 + 7) as u8);
        let input_words = unpack_lanes::<u64>(&input);
        write_local_words(&mut sel, place_id(1), &input_words);
        sel.packed_integer_unary(place_id(2), UnOp::Deinterleave3U8x16, &packed_argument(1))
            .unwrap();
        sel.packed_integer_unary(place_id(3), UnOp::Interleave3U8x16, &packed_argument(2))
            .unwrap();
        assert_eq!(read_local_words(&sel.code, 12, 6, 18), input_words);
    }

    // 2. ShuffleI16x8, AlignRightBytesU8x16, ShiftLanesI16x8, ShiftLanesU16x8.
    let left_i16: [i16; 8] = [1, 2, 3, -8, -1, 0x1234, -32768, 100];
    let right_i16: [i16; 8] = [2, -1, 16, -2, -20, 4, -16, 0];
    let (left_bytes, right_bytes) = (pack_16(left_i16), pack_16(right_i16));
    assert_eq!(
        unpack_16::<i16, 8>(run_binary_16(
            BinOp::ShuffleI16x8 {
                lanes: [0, 8, 1, 9, 7, 15, 3, 11]
            },
            left_bytes,
            right_bytes,
        )),
        [
            left_i16[0],
            right_i16[0],
            left_i16[1],
            right_i16[1],
            left_i16[7],
            right_i16[7],
            left_i16[3],
            right_i16[3],
        ]
    );
    assert_eq!(
        run_binary_16(
            BinOp::AlignRightBytesU8x16 { count: 5 },
            left_bytes,
            right_bytes
        ),
        std::array::from_fn(|byte_index| {
            if byte_index + 5 < 16 {
                right_bytes[byte_index + 5]
            } else {
                left_bytes[byte_index - 11]
            }
        })
    );
    assert_eq!(
        unpack_16::<i16, 8>(run_binary_16(
            BinOp::ShiftLanesI16x8,
            left_bytes,
            right_bytes
        )),
        std::array::from_fn(|lane| {
            let shift = (right_i16[lane] as u16 as u8) as i8;
            if shift >= 16 {
                0
            } else if shift >= 0 {
                ((left_i16[lane] as u16) << shift) as i16
            } else {
                left_i16[lane] >> (-i32::from(shift)).min(15)
            }
        })
    );
    assert_eq!(
        unpack_16::<u16, 8>(run_binary_16(
            BinOp::ShiftLanesU16x8,
            left_bytes,
            right_bytes
        )),
        std::array::from_fn(|lane| {
            let shift = (right_i16[lane] as u16 as u8) as i8;
            let value = left_i16[lane] as u16;
            if shift.unsigned_abs() >= 16 {
                0
            } else if shift >= 0 {
                value << shift
            } else {
                value >> -shift
            }
        })
    );

    // 3. ClmulStepU64x2: clmul64(left_low, right_low) ^ clmul64(left_high, right_high).
    let clmul64 = |left: u64, right: u64| -> u128 {
        (0..64).fold(0u128, |product, bit| {
            if ((right >> bit) & 1) != 0 {
                product ^ (u128::from(left) << bit)
            } else {
                product
            }
        })
    };
    let left_lanes = [0x8000_0000_0000_0003u64, 0x0123_4567_89ab_cdef];
    let right_lanes = [0x0000_0000_0000_0005u64, 0xfedc_ba98_7654_3211];
    let clmul_out = run_binary_16(
        BinOp::ClmulStepU64x2,
        pack_16(left_lanes),
        pack_16(right_lanes),
    );
    assert_eq!(
        u128::from_le_bytes(clmul_out),
        clmul64(left_lanes[0], right_lanes[0]) ^ clmul64(left_lanes[1], right_lanes[1])
    );

    // 4. BroadcastPairI16x4ToI16x16 & Permute2x128I16x16.
    {
        let mut sel = selector();
        sel.set_locals([
            (place_id(1), 0),
            (place_id(2), 1),
            (place_id(3), 2),
            (place_id(4), 6),
        ]);
        let (first_word, second_word) = (0x1111_2222_3333_4444u64, 0x5555_6666_7777_8888u64);
        write_local_words(&mut sel, place_id(1), &[first_word]);
        write_local_words(&mut sel, place_id(2), &[second_word]);
        sel.packed_integer_binary(
            place_id(3),
            BinOp::BroadcastPairI16x4ToI16x16,
            &packed_argument(1),
            &packed_argument(2),
        )
        .unwrap();
        // Permute2x128 with imm = 0x81: low half = left high (1), high half = zero (8).
        sel.packed_integer_binary(
            place_id(4),
            BinOp::Permute2x128I16x16 { imm: 0x81 },
            &packed_argument(3),
            &packed_argument(3),
        )
        .unwrap();
        assert_eq!(
            read_local_words(&sel.code, 2, 4, 10),
            vec![first_word, first_word, second_word, second_word]
        );
        assert_eq!(
            read_local_words(&sel.code, 6, 4, 10),
            vec![second_word, second_word, 0, 0]
        );
    }
}

#[test]
fn packed_integer_ternary_all_10_ops_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::PackedIntegerTernaryOperation as TernOp;

    // 1. TableLookup2U8x16.
    let table_zero: [u8; 16] = std::array::from_fn(|index| 10 + index as u8);
    let table_one: [u8; 16] = std::array::from_fn(|index| 100 + index as u8);
    let indices: [u8; 16] = [0, 15, 16, 31, 32, 255, 5, 20, 1, 17, 14, 30, 33, 0, 16, 200];
    assert_eq!(
        run_ternary_16(TernOp::TableLookup2U8x16, table_zero, table_one, indices),
        std::array::from_fn(|lane| match indices[lane] {
            slot if slot < 16 => table_zero[usize::from(slot)],
            slot if slot < 32 => table_one[usize::from(slot - 16)],
            _ => 0,
        })
    );

    // 2. MulAddI16x8 & MulSubI16x8.
    let first_i16: [i16; 8] = [10, -20, 300, -400, 1, -1, 0, 123];
    let second_i16: [i16; 8] = [3, 4, 200, 100, -5, -7, 999, 2];
    let accumulator_i16: [i16; 8] = [100, 50, 1000, -1000, 0, 10, 42, -200];
    let (first_bytes, second_bytes, accumulator_bytes) = (
        pack_16(first_i16),
        pack_16(second_i16),
        pack_16(accumulator_i16),
    );
    assert_eq!(
        unpack_16::<i16, 8>(run_ternary_16(
            TernOp::MulAddI16x8,
            first_bytes,
            second_bytes,
            accumulator_bytes
        )),
        std::array::from_fn(|lane| accumulator_i16[lane]
            .wrapping_add(first_i16[lane].wrapping_mul(second_i16[lane])))
    );
    assert_eq!(
        unpack_16::<i16, 8>(run_ternary_16(
            TernOp::MulSubI16x8,
            first_bytes,
            second_bytes,
            accumulator_bytes
        )),
        std::array::from_fn(|lane| accumulator_i16[lane]
            .wrapping_sub(first_i16[lane].wrapping_mul(second_i16[lane])))
    );

    // 3. WidenMulAddU8x8ToU16x8, UdotAddU8x16ToU32x4, SdotAddI8x16ToI32x4, UsdotAddU8I8x16ToI32x4.
    let accumulator_u16: [u16; 8] = unpack_16(accumulator_bytes);
    assert_eq!(
        unpack_16::<u16, 8>(run_ternary_16(
            TernOp::WidenMulAddU8x8ToU16x8,
            table_zero,
            table_one,
            accumulator_bytes
        )),
        std::array::from_fn(|lane| {
            accumulator_u16[lane]
                .wrapping_add(u16::from(table_zero[lane]) * u16::from(table_one[lane]))
        })
    );
    let accumulator_u32: [u32; 4] = unpack_16(accumulator_bytes);
    assert_eq!(
        unpack_16::<u32, 4>(run_ternary_16(
            TernOp::UdotAddU8x16ToU32x4,
            table_zero,
            table_one,
            accumulator_bytes
        )),
        std::array::from_fn(|group| {
            (0..4).fold(accumulator_u32[group], |sum, offset| {
                sum.wrapping_add(
                    u32::from(table_zero[4 * group + offset])
                        * u32::from(table_one[4 * group + offset]),
                )
            })
        })
    );
    for (operation, left_signed) in [
        (TernOp::SdotAddI8x16ToI32x4, true),
        (TernOp::UsdotAddU8I8x16ToI32x4, false),
    ] {
        assert_eq!(
            unpack_16::<i32, 4>(run_ternary_16(
                operation,
                table_zero,
                indices,
                accumulator_bytes
            )),
            std::array::from_fn(|group| {
                (0..4).fold(accumulator_u32[group] as i32, |sum, offset| {
                    let left_lane = if left_signed {
                        i32::from(table_zero[4 * group + offset] as i8)
                    } else {
                        i32::from(table_zero[4 * group + offset])
                    };
                    sum.wrapping_add(left_lane * i32::from(indices[4 * group + offset] as i8))
                })
            })
        );
    }
}

// Float vectors may span up to eight words. Give each input and the
// result its own eight-word slot regardless of the active lane count.
fn run_packed_float(
    inputs: &[&[u8]],
    output_size: usize,
    emit: impl FnOnce(&mut Selector<'_>, PlaceId) -> Result<(), String>,
) -> Vec<u8> {
    let mut selector = selector();
    selector.set_locals((0..=inputs.len()).map(|index| (place_id(index as u64 + 1), index * 8)));
    for (index, input) in inputs.iter().enumerate() {
        write_packed_bytes(&mut selector, place_id(index as u64 + 1), input);
    }
    emit(&mut selector, place_id(inputs.len() as u64 + 1)).unwrap();
    let output_slot = inputs.len() * 8;
    read_packed_bytes(&selector, output_slot, output_size, output_slot + 8)
}

#[test]
fn packed_float_binary_and_ternary_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as BinOp, PackedFloatTernaryOperation as TernOp,
    };

    let run_bin = |operation: BinOp, left: &[u8], right: &[u8], output_size: usize| {
        run_packed_float(&[left, right], output_size, |selector, result| {
            selector.packed_float_binary(
                result,
                operation,
                &packed_argument(1),
                &packed_argument(2),
            )
        })
    };
    let run_tern =
        |operation: TernOp, first: &[u8], second: &[u8], third: &[u8], output_size: usize| {
            run_packed_float(&[first, second, third], output_size, |selector, result| {
                selector.packed_float_ternary(
                    result,
                    operation,
                    &packed_argument(1),
                    &packed_argument(2),
                    &packed_argument(3),
                )
            })
        };
    let check_f32_bin = |left: &[f32],
                         right: &[f32],
                         left_bytes: &[u8],
                         right_bytes: &[u8],
                         cases: &[(BinOp, fn(f32, f32) -> u32)]| {
        let output_size = left.len() * 4;
        for &(operation, lane_op) in cases {
            assert_eq!(
                unpack_lanes::<u32>(&run_bin(operation, left_bytes, right_bytes, output_size)),
                left.iter()
                    .zip(right.iter())
                    .map(|(&left_lane, &right_lane)| lane_op(left_lane, right_lane))
                    .collect::<Vec<_>>(),
                "{operation:?}"
            );
        }
    };

    // F32x4 binary ops (including -0.0 / +0.0 / NaN edge cases).
    let left4 = [1.5f32, -2.25, -0.0, f32::NAN];
    let right4 = [0.5f32, -2.25, 0.0, 3.0];
    let (left4_bytes, right4_bytes) = (pack_lanes(&left4), pack_lanes(&right4));
    #[rustfmt::skip]
    let f32x4_cases: &[(BinOp, &[u32])] = &[
        (BinOp::AddF32x4, &[(1.5f32 + 0.5).to_bits(), (-2.25f32 + -2.25).to_bits(), (-0.0f32 + 0.0).to_bits()]),
        (BinOp::SubF32x4, &[(1.5f32 - 0.5).to_bits(), (-2.25f32 - -2.25).to_bits(), (-0.0f32 - 0.0).to_bits()]),
        (BinOp::MulF32x4, &[(1.5f32 * 0.5).to_bits(), (-2.25f32 * -2.25).to_bits(), (-0.0f32 * 0.0).to_bits()]),
        (BinOp::DivF32x4, &[(1.5f32 / 0.5).to_bits(), (-2.25f32 / -2.25).to_bits()]),
        (BinOp::CmpEqF32x4, &[0, u32::MAX, u32::MAX, 0]),
        (BinOp::CmpLtF32x4, &[0, 0, 0, 0]),
        (BinOp::CmpLeF32x4, &[0, u32::MAX, u32::MAX, 0]),
        (BinOp::MinF32x4, &[0.5f32.to_bits(), (-2.25f32).to_bits(), (-0.0f32).to_bits(), 3.0f32.to_bits()]),
        (BinOp::MaxF32x4, &[1.5f32.to_bits(), (-2.25f32).to_bits(), 0.0f32.to_bits(), 3.0f32.to_bits()]),
    ];
    for &(operation, expected_prefix) in f32x4_cases {
        assert_eq!(
            &unpack_lanes::<u32>(&run_bin(operation, &left4_bytes, &right4_bytes, 16))
                [..expected_prefix.len()],
            expected_prefix,
            "{operation:?}"
        );
    }

    // ConcatPairF32x4ToF32x8 + F32x8 + F32x16 ops.
    let concat = run_bin(
        BinOp::ConcatPairF32x4ToF32x8,
        &left4_bytes,
        &right4_bytes,
        32,
    );
    assert_eq!(
        (&concat[..16], &concat[16..]),
        (&left4_bytes[..], &right4_bytes[..])
    );
    let left8 = [1.0f32, 2.0, -3.0, 4.0, 5.0, -6.0, 7.0, 8.0];
    let right8 = [0.5f32, 3.0, -3.0, 1.0, 2.0, -7.0, 7.0, 9.0];
    let (left8_bytes, right8_bytes) = (pack_lanes(&left8), pack_lanes(&right8));
    check_f32_bin(
        &left8,
        &right8,
        &left8_bytes,
        &right8_bytes,
        &[
            (BinOp::AddF32x8, |left, right| (left + right).to_bits()),
            (BinOp::SubF32x8, |left, right| (left - right).to_bits()),
            (BinOp::MulF32x8, |left, right| (left * right).to_bits()),
            (
                BinOp::CmpLtF32x8,
                |left, right| if left < right { u32::MAX } else { 0 },
            ),
            (BinOp::MinF32x8, |left, right| left.min(right).to_bits()),
            (BinOp::MaxF32x8, |left, right| left.max(right).to_bits()),
        ],
    );
    let left16: Vec<f32> = (0..16).map(|index| (index as f32) * 0.5 - 3.0).collect();
    let right16: Vec<f32> = (0..16)
        .map(|index| (15 - index) as f32 * 0.25 + 1.0)
        .collect();
    let (left16_bytes, right16_bytes) = (pack_lanes(&left16), pack_lanes(&right16));
    check_f32_bin(
        &left16,
        &right16,
        &left16_bytes,
        &right16_bytes,
        &[
            (BinOp::AddF32x16, |left, right| (left + right).to_bits()),
            (BinOp::MulF32x16, |left, right| (left * right).to_bits()),
        ],
    );

    // F64x2 ops.
    let (left2, right2) = ([1.25f64, -3.5], [2.5f64, -3.5]);
    let (left2_bytes, right2_bytes) = (pack_lanes(&left2), pack_lanes(&right2));
    #[rustfmt::skip]
    let f64x2_cases: &[(BinOp, [u64; 2])] = &[
        (BinOp::AddF64x2, [(1.25f64 + 2.5).to_bits(), (-3.5f64 + -3.5).to_bits()]),
        (BinOp::DivF64x2, [(1.25f64 / 2.5).to_bits(), (-3.5f64 / -3.5).to_bits()]),
        (BinOp::CmpLtF64x2, [u64::MAX, 0]),
        (BinOp::CmpLeF64x2, [u64::MAX, u64::MAX]),
        (BinOp::MaxF64x2, [2.5f64.to_bits(), (-3.5f64).to_bits()]),
    ];
    for &(operation, expected) in f64x2_cases {
        assert_eq!(
            unpack_lanes::<u64>(&run_bin(operation, &left2_bytes, &right2_bytes, 16)),
            expected.to_vec()
        );
    }

    // Ternary FMA (F32x4, F32x8, F32x16, F64x2) + BitSelect (F32x4, F32x8).
    let fma4_left = [1.5f32, -2.25, 3.0, -4.0];
    let fma4_right = [0.5f32, 4.0, -1.5, 2.5];
    let addend4 = [0.25f32, 1.0, -2.0, 5.0];
    let addend8 = [10.0f32; 8];
    let addend16 = vec![0.125f32; 16];
    let expected_fma_f32 = |left: &[f32], right: &[f32], addend: &[f32]| -> Vec<u32> {
        (0..left.len())
            .map(|index| left[index].mul_add(right[index], addend[index]).to_bits())
            .collect()
    };
    assert_eq!(
        unpack_lanes::<u32>(&run_tern(
            TernOp::FmaF32x4,
            &pack_lanes(&fma4_left),
            &pack_lanes(&fma4_right),
            &pack_lanes(&addend4),
            16,
        )),
        expected_fma_f32(&fma4_left, &fma4_right, &addend4)
    );
    assert_eq!(
        unpack_lanes::<u32>(&run_tern(
            TernOp::FmaF32x8,
            &pack_lanes(&addend8),
            &left8_bytes,
            &right8_bytes,
            32,
        )),
        expected_fma_f32(&left8, &right8, &addend8)
    );
    assert_eq!(
        unpack_lanes::<u32>(&run_tern(
            TernOp::FmaF32x16,
            &pack_lanes(&addend16),
            &left16_bytes,
            &right16_bytes,
            64,
        )),
        expected_fma_f32(&left16, &right16, &addend16)
    );
    let addend2 = [0.75f64, -1.25];
    assert_eq!(
        unpack_lanes::<u64>(&run_tern(
            TernOp::FmaF64x2,
            &left2_bytes,
            &right2_bytes,
            &pack_lanes(&addend2),
            16,
        )),
        (0..2)
            .map(|index| left2[index]
                .mul_add(right2[index], addend2[index])
                .to_bits())
            .collect::<Vec<_>>()
    );
    for (operation, mask_bytes, left_bytes, right_bytes, size) in [
        (
            TernOp::BitSelectF32x4,
            pack_lanes(&[u32::MAX, 0, 0xFFFF_0000, 0x0000_FFFF]),
            left4_bytes.as_slice(),
            right4_bytes.as_slice(),
            16usize,
        ),
        (
            TernOp::BitSelectF32x8,
            pack_lanes(&[
                u32::MAX,
                0,
                u32::MAX,
                0,
                0,
                u32::MAX,
                0xF0F0_F0F0,
                0x0F0F_0F0F,
            ]),
            left8_bytes.as_slice(),
            right8_bytes.as_slice(),
            32,
        ),
    ] {
        let selected = run_tern(operation, &mask_bytes, left_bytes, right_bytes, size);
        for byte_index in 0..size {
            assert_eq!(
                selected[byte_index],
                (left_bytes[byte_index] & mask_bytes[byte_index])
                    | (right_bytes[byte_index] & !mask_bytes[byte_index])
            );
        }
    }
}

#[test]
fn packed_float_unary_all_30_ops_execute_bit_exact_on_alpha_vm() {
    use semantic_vocabulary::PackedFloatUnaryOperation as UnOp;

    let run_un = |operation: UnOp, input: &[u8], output_size: usize| {
        run_packed_float(&[input], output_size, |selector, result| {
            selector.packed_float_unary(result, operation, &packed_argument(1))
        })
    };

    // 1. Copy / Half / Load / Store / Splat / Shuffle / Neg / Abs.
    let lanes4 = [1.5f32, -2.25, -0.0, 9.0];
    let lanes4_bytes = pack_lanes(&lanes4);
    let lanes2 = [4.0f64, -9.0];
    let lanes2_bytes = pack_lanes(&lanes2);
    let lanes8 = [1.0f32, -2.0, 3.0, -4.0, 5.0, -6.0, 7.0, -8.0];
    let lanes8_bytes = pack_lanes(&lanes8);
    for (operation, input, expected) in [
        (
            UnOp::LoadLeF32x4,
            lanes4_bytes.as_slice(),
            lanes4_bytes.as_slice(),
        ),
        (
            UnOp::StoreLeF32x4,
            lanes4_bytes.as_slice(),
            lanes4_bytes.as_slice(),
        ),
        (
            UnOp::LoadLeF64x2,
            lanes2_bytes.as_slice(),
            lanes2_bytes.as_slice(),
        ),
        (
            UnOp::StoreLeF64x2,
            lanes2_bytes.as_slice(),
            lanes2_bytes.as_slice(),
        ),
        (
            UnOp::LowHalfF32x8,
            lanes8_bytes.as_slice(),
            &lanes8_bytes[..16],
        ),
        (
            UnOp::HighHalfF32x8,
            lanes8_bytes.as_slice(),
            &lanes8_bytes[16..],
        ),
    ] {
        assert_eq!(run_un(operation, input, 16), expected);
    }
    assert_eq!(
        unpack_lanes::<u32>(&run_un(UnOp::SplatF32x8, &pack_lanes(&[-3.75f32]), 32)),
        vec![(-3.75f32).to_bits(); 8]
    );
    assert_eq!(
        unpack_lanes::<u32>(&run_un(
            UnOp::ShuffleF32x4 {
                control: 0b00_11_01_10,
            },
            &lanes4_bytes,
            16,
        )),
        [2, 1, 3, 0].map(|index| lanes4[index].to_bits()).to_vec()
    );
    assert_eq!(
        unpack_lanes::<u32>(&run_un(UnOp::NegF32x4, &lanes4_bytes, 16)),
        lanes4.map(|value| value.to_bits() ^ 0x8000_0000).to_vec()
    );
    assert_eq!(
        unpack_lanes::<u32>(&run_un(UnOp::NegF32x8, &lanes8_bytes, 32)),
        lanes8.map(|value| value.to_bits() ^ 0x8000_0000).to_vec()
    );
    assert_eq!(
        unpack_lanes::<u32>(&run_un(UnOp::AbsF32x4, &lanes4_bytes, 16)),
        lanes4.map(|value| value.to_bits() & 0x7fff_ffff).to_vec()
    );
    assert_eq!(
        unpack_lanes::<u64>(&run_un(UnOp::NegF64x2, &lanes2_bytes, 16)),
        lanes2
            .map(|value| value.to_bits() ^ 0x8000_0000_0000_0000)
            .to_vec()
    );
    assert_eq!(
        unpack_lanes::<u64>(&run_un(UnOp::AbsF64x2, &lanes2_bytes, 16)),
        lanes2
            .map(|value| value.to_bits() & 0x7fff_ffff_ffff_ffff)
            .to_vec()
    );

    // 2. Sqrt.
    assert_eq!(
        unpack_lanes::<u32>(&run_un(
            UnOp::SqrtF32x4,
            &pack_lanes(&[0.0f32, 2.25, 9.0, 16.0]),
            16,
        )),
        [0.0f32, 1.5, 3.0, 4.0].map(f32::to_bits).to_vec()
    );
    assert_eq!(
        unpack_lanes::<u64>(&run_un(UnOp::SqrtF64x2, &pack_lanes(&[4.0f64, 2.25]), 16)),
        [2.0f64.to_bits(), 1.5f64.to_bits()].to_vec()
    );

    // 3. Horizontal reductions (Hsum, Hmin, Hmax).
    let hsum8_expected = ((lanes8[0] + lanes8[4]) + (lanes8[1] + lanes8[5]))
        + ((lanes8[2] + lanes8[6]) + (lanes8[3] + lanes8[7]));
    for (operation, input, expected) in [
        (
            UnOp::HsumF32x4,
            lanes4_bytes.as_slice(),
            ((lanes4[0] + lanes4[1]) + (lanes4[2] + lanes4[3])).to_bits(),
        ),
        (
            UnOp::HminF32x4,
            lanes4_bytes.as_slice(),
            (-2.25f32).to_bits(),
        ),
        (UnOp::HmaxF32x4, lanes4_bytes.as_slice(), 9.0f32.to_bits()),
        (
            UnOp::HsumF32x8,
            lanes8_bytes.as_slice(),
            hsum8_expected.to_bits(),
        ),
    ] {
        assert_eq!(
            unpack_lanes::<u32>(&run_un(operation, input, 4)),
            vec![expected]
        );
    }
    for (operation, expected) in [
        (UnOp::HsumF64x2, (lanes2[0] + lanes2[1]).to_bits()),
        (UnOp::HminF64x2, (-9.0f64).to_bits()),
        (UnOp::HmaxF64x2, 4.0f64.to_bits()),
    ] {
        assert_eq!(
            unpack_lanes::<u64>(&run_un(operation, &lanes2_bytes, 8)),
            vec![expected]
        );
    }

    // 4. i32 <-> f32 conversions (including saturating NaN/overflow/underflow).
    let integers4 = [0i32, -42, 123456, i32::MIN];
    let integers8 = [-100i32, -1, 0, 1, 7, 1024, 999_999, i32::MAX];
    assert_eq!(
        unpack_lanes::<u32>(&run_un(
            UnOp::ConvertI32x4ToF32x4,
            &pack_lanes(&integers4),
            16
        )),
        integers4.map(|value| (value as f32).to_bits()).to_vec()
    );
    assert_eq!(
        unpack_lanes::<u32>(&run_un(
            UnOp::ConvertI32x8ToF32x8,
            &pack_lanes(&integers8),
            32
        )),
        integers8.map(|value| (value as f32).to_bits()).to_vec()
    );
    let sat4 = [3.9f32, -4.9, 1e30, f32::NAN];
    assert_eq!(
        unpack_lanes::<u32>(&run_un(
            UnOp::ConvertF32x4ToI32x4Saturating,
            &pack_lanes(&sat4),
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
        unpack_lanes::<u32>(&run_un(
            UnOp::ConvertF32x8ToI32x8Saturating,
            &pack_lanes(&sat8),
            32
        )),
        [i32::MIN, i32::MIN, 0, 0, 42, i32::MAX, i32::MAX, i32::MIN]
            .map(|value| value as u32)
            .to_vec()
    );

    // 5. f16 <-> f32 conversions (zero, subnormal, normal, inf, NaN, nearest-even rounding).
    let half4: [u16; 4] = [0x0000, 0x0001, 0x3c00, 0xfc00]; // +0, min subnormal, 1.0, -inf
    assert_eq!(
        unpack_lanes::<u32>(&run_un(UnOp::ConvertF16x4ToF32x4, &pack_lanes(&half4), 16)),
        vec![0x0000_0000, 0x3380_0000, 0x3f80_0000, 0xff80_0000]
    );
    let half8: [u16; 8] = [
        0x8000, 0x03ff, 0x0400, 0x7bff, 0x7c00, 0x7c01, 0xbc00, 0x4000,
    ];
    let f8_from_half = run_un(UnOp::ConvertF16x8ToF32x8, &pack_lanes(&half8), 32);
    assert_eq!(
        unpack_lanes::<u16>(&run_un(UnOp::ConvertF32x8ToF16x8, &f8_from_half, 16)),
        vec![
            0x8000, 0x03ff, 0x0400, 0x7bff, 0x7c00, 0x7e01, 0xbc00, 0x4000
        ]
    );
    // Exact nearest-even boundary cases for single_to_half.
    let boundary_f32: [u32; 4] = [0x3300_0000, 0x3300_0001, 0x3f80_1000, 0x3f80_3000];
    assert_eq!(
        unpack_lanes::<u16>(&run_un(
            UnOp::ConvertF32x4ToF16x4,
            &pack_lanes(&boundary_f32),
            8
        )),
        vec![0x0000, 0x0001, 0x3c00, 0x3c02]
    );
}

#[test]
fn wide_128_bit_scalar_references_execute_on_alpha_vm() {
    use semantic_vocabulary::IntegerValue;
    use terminal_psi::StructuralAccess;

    let u64_ty = type_id(1);
    let u128_ty = type_id(2);
    let i128_ty = type_id(3);
    let ref_u64 = type_id(4);
    let ref_u128_mut = type_id(5);
    let ref_i128_shared = type_id(6);

    let rows = vec![
        primitive_scalar_type(u64_ty, unsigned_scalar(64)),
        primitive_scalar_type(u128_ty, unsigned_scalar(128)),
        primitive_scalar_type(i128_ty, signed_scalar(128)),
        reference_type(ref_u64, u64_ty, StructuralAccess::SharedBorrow),
        reference_type(ref_u128_mut, u128_ty, StructuralAccess::MutableBorrow),
        reference_type(ref_i128_shared, i128_ty, StructuralAccess::SharedBorrow),
    ];

    let mut instruction_selector = selector_with_resolver(&rows);

    // Type classification checks: 128-bit scalar references use pointer slots,
    // not 64-bit scalar reference descriptors.
    assert!(instruction_selector.type_is_wide_scalar(u128_ty));
    assert!(instruction_selector.type_is_wide_scalar(i128_ty));
    assert!(!instruction_selector.type_is_wide_scalar(u64_ty));
    assert!(instruction_selector.type_is_wide_scalar_reference(ref_u128_mut));
    assert!(instruction_selector.type_is_wide_scalar_reference(ref_i128_shared));
    assert!(!instruction_selector.type_is_wide_scalar_reference(ref_u64));
    assert!(instruction_selector.type_is_scalar_reference(ref_u64));
    assert!(!instruction_selector.type_is_scalar_reference(ref_u128_mut));
    assert!(!instruction_selector.type_is_scalar_reference(ref_i128_shared));

    // Layout:
    //   place_id(1): u128 local (2 words: slots 0..2)
    //   place_id(2): @mutable u128 local reference pointing to place_id(1) (1 word: slot 2)
    //   place_id(3): readonly @i128 parameter pointer pointing to place_id(1) (1 word: slot 3)
    //   value_id(1..=4): wide u128 values (slots 4..12)
    instruction_selector.set_local_slots(&[(1, 0), (2, 2), (3, 3)]);
    instruction_selector.set_place_type_ids(&[
        (1, u128_ty),
        (2, ref_u128_mut),
        (3, ref_i128_shared),
    ]);
    instruction_selector.set_primitive_locals([
        (place_id(1), closed_unsigned(128)),
        (place_id(3), closed_signed(128)),
    ]);
    instruction_selector.set_readonly_param_places([place_id(3)]);
    instruction_selector.set_value_type_ids(&[
        (1, closed_unsigned(128)),
        (2, closed_unsigned(128)),
        (3, closed_unsigned(128)),
        (4, closed_unsigned(128)),
    ]);
    instruction_selector.set_wide_values([
        (value_id(1), 4),
        (value_id(2), 6),
        (value_id(3), 8),
        (value_id(4), 10),
    ]);

    let initial: u128 = 0x1122_3344_5566_7788_99AA_BBCC_DDEE_FF01;
    let updated: u128 = 0xFEDC_BA98_7654_3210_0123_4567_89AB_CDEF;

    instruction_selector
        .wide_constant(value_id(1), IntegerValue::Unsigned(initial))
        .unwrap();
    instruction_selector
        .wide_constant(value_id(2), IntegerValue::Unsigned(updated))
        .unwrap();

    // Establish place_id(1) = value_id(1), bind place_id(2) = &place_id(1),
    // read value_id(3) = *place_id(2), store *place_id(2) = value_id(2),
    // then read value_id(4) = place_id(1).
    instruction_selector.local_address(place_id(1)).unwrap();
    instruction_selector
        .store_wide_to_scratch(value_id(1))
        .unwrap();
    instruction_selector.local_address(place_id(1)).unwrap();
    instruction_selector
        .code
        .push(Instruction::Mov(TEMP1, SCRATCH));
    instruction_selector
        .store_place_u64(place_id(2), 0, TEMP1)
        .unwrap();
    instruction_selector
        .primitive_scalar_read(value_id(3), unsigned_scalar(128), place_id(2), &[], &[])
        .unwrap();
    instruction_selector
        .primitive_local_store(place_id(2), value_id(2))
        .unwrap();
    instruction_selector
        .primitive_scalar_read(value_id(4), unsigned_scalar(128), place_id(1), &[], &[])
        .unwrap();

    // Negative twin: writing through a readonly shared @i128 parameter must fail closed.
    assert!(
        instruction_selector
            .primitive_local_store(place_id(3), value_id(2))
            .is_err()
    );

    assert_eq!(
        eval_wide_slot(&instruction_selector.code, &[], 8, 12),
        initial
    );
    assert_eq!(
        eval_wide_slot(&instruction_selector.code, &[], 10, 12),
        updated
    );
}

#[test]
fn byte_sequence_fixed_and_runtime_index_execute_on_alpha_vm() {
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralFieldType, StructuralPathSegment,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    let u8_scalar = unsigned_scalar(8);
    let u8_closed = closed_unsigned(8);
    let u64_scalar = unsigned_scalar(64);
    let (
        u8_type,
        ref_u8_shared,
        shared_view_type,
        mutable_view_type,
        bounded_owned_type,
        bounded_view_type,
        holder_type,
    ) = (
        type_id(1),
        type_id(2),
        type_id(3),
        type_id(4),
        type_id(5),
        type_id(6),
        type_id(7),
    );
    let rows = vec![
        primitive_scalar_type(u8_type, u8_scalar),
        reference_type(ref_u8_shared, u8_type, StructuralAccess::SharedBorrow),
        no_cleanup(structural_type(
            shared_view_type,
            3,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }),
        )),
        no_cleanup(structural_type(
            mutable_view_type,
            4,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        )),
        no_cleanup(structural_type(
            bounded_owned_type,
            5,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity: 16 }),
        )),
        no_cleanup(structural_type(
            bounded_view_type,
            6,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
                access: Some(StructuralAccess::SharedBorrow),
                capacity: 8,
            }),
        )),
        no_cleanup(packed_record_type(
            holder_type,
            vec![
                relevant_field(field_id(1), 10, StructuralFieldType::Scalar(u64_scalar)),
                relevant_field(
                    field_id(2),
                    11,
                    StructuralFieldType::Structural(bounded_owned_type),
                ),
                relevant_field(
                    field_id(3),
                    12,
                    StructuralFieldType::Structural(shared_view_type),
                ),
                relevant_field(
                    field_id(4),
                    13,
                    StructuralFieldType::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                        capacity: 8,
                    }),
                ),
            ],
        )),
    ];
    let resolver = StructuralLayoutResolver::new(&rows).unwrap();
    let holder_words = (resolver.shape(holder_type).unwrap().byte_size as usize).div_ceil(8);
    assert_eq!(holder_words, 8);

    // Phase A: Direct ByteSequence carriers (BorrowedView, BoundedOwned,
    // mutable BorrowedView subslice, BoundedView). Keeps <= 16 ValueIds so
    // the raw-evaluation test harness maps all values into R16..R31.
    //   place 1: shared literal view "Omega!" (2 words: 0..2)
    //   place 2: shared literal view "abcdef" (2 words: 2..4)
    //   place 3: BoundedOwned(16) local (3 words: 4..7)
    //   place 4: mutable BorrowedView subslice [1..5] over place 3 (2 words: 7..9)
    //   place 5: BoundedView(8) pointing directly to place 3's inline payload (1 word: 9..10)
    let mut direct_selector = Selector {
        resolver: Some(resolver),
        ..selector()
    };
    direct_selector.set_local_slots(&[(1, 0), (2, 2), (3, 4), (4, 7), (5, 9)]);
    direct_selector.set_place_type_ids(&[
        (1, shared_view_type),
        (2, shared_view_type),
        (3, bounded_owned_type),
        (4, mutable_view_type),
        (5, bounded_view_type),
    ]);
    direct_selector.set_byte_locals([
        (place_id(1), LocalByteSequence::ViewSlot { writable: false }),
        (place_id(2), LocalByteSequence::ViewSlot { writable: false }),
        (
            place_id(3),
            LocalByteSequence::BoundedOwned { capacity: 16 },
        ),
        (place_id(4), LocalByteSequence::ViewSlot { writable: true }),
    ]);
    // v1=2 (idx), v2=5 (idx), v3=6 (len), v4=1 (start), v5=3 (idx), v6='Q', v7='Z'
    // Outputs: v8..v15 (8 outputs, 15 ValueIds total <= 16)
    direct_selector.set_value_type_ids(&[(6, u8_closed), (7, u8_closed)]);

    // Indexing a ByteSequence yields a u8 leaf, never a scalar reference descriptor.
    assert!(
        !direct_selector
            .prefix_ends_at_scalar_reference(place_id(1), &[StructuralPathSegment::FixedIndex(0)],)
    );

    // 1. Direct BorrowedView ("Omega!"): FixedIndex(0) -> 'O', RuntimeIndex(2) -> 'e'.
    direct_selector
        .establish_byte_sequence_literal(place_id(1), b"Omega!")
        .unwrap();
    direct_selector
        .read_local_projected_scalar(
            place_id(1),
            &[StructuralPathSegment::FixedIndex(0)],
            &[],
            u8_scalar,
            value_id(8),
        )
        .unwrap();
    direct_selector
        .read_local_projected_scalar(
            place_id(1),
            &[StructuralPathSegment::RuntimeIndex {
                index: value_id(1),
                obligation: obligation_id(1),
            }],
            &[runtime_index_operand(value_id(1), 1, 6, obligation_id(1))],
            u8_scalar,
            value_id(9),
        )
        .unwrap();

    // 2. Direct BoundedOwned(16) copied from "abcdef":
    //    FixedIndex(0) -> 'a' (+8 payload offset), FixedIndex(3) store 'Q' (byte_offset 11),
    //    RuntimeIndex(5) store 'Z', read back via RuntimeIndex(5) and verify length header == 6.
    direct_selector
        .establish_byte_sequence_literal(place_id(2), b"abcdef")
        .unwrap();
    direct_selector
        .byte_sequence_store(place_id(3), place_id(2), value_id(3))
        .unwrap();
    direct_selector
        .read_local_projected_scalar(
            place_id(3),
            &[StructuralPathSegment::FixedIndex(0)],
            &[],
            u8_scalar,
            value_id(10),
        )
        .unwrap();
    direct_selector
        .store_local_projected_scalar(
            place_id(3),
            &[StructuralPathSegment::FixedIndex(3)],
            &[],
            value_id(6),
            11,
            1,
        )
        .unwrap();
    direct_selector
        .store_local_projected_scalar(
            place_id(3),
            &[StructuralPathSegment::RuntimeIndex {
                index: value_id(2),
                obligation: obligation_id(2),
            }],
            &[runtime_index_operand(value_id(2), 1, 16, obligation_id(2))],
            value_id(7),
            0,
            1,
        )
        .unwrap();
    direct_selector
        .read_local_projected_scalar(
            place_id(3),
            &[StructuralPathSegment::RuntimeIndex {
                index: value_id(2),
                obligation: obligation_id(3),
            }],
            &[runtime_index_operand(value_id(2), 1, 16, obligation_id(3))],
            u8_scalar,
            value_id(11),
        )
        .unwrap();
    direct_selector
        .byte_sequence_length(place_id(3), 0, value_id(12))
        .unwrap();

    // 3. Mutable BorrowedView subslice [1..5] over place 3 (currently "bcQe"):
    //    FixedIndex(0) store 'Z', RuntimeIndex(3) store 'Q', read back via view and backing buffer.
    direct_selector
        .byte_sequence_subslice(place_id(4), place_id(3), value_id(4), value_id(2))
        .unwrap();
    direct_selector
        .store_local_projected_scalar(
            place_id(4),
            &[StructuralPathSegment::FixedIndex(0)],
            &[],
            value_id(7),
            0,
            1,
        )
        .unwrap();
    direct_selector
        .store_local_projected_scalar(
            place_id(4),
            &[StructuralPathSegment::RuntimeIndex {
                index: value_id(5),
                obligation: obligation_id(4),
            }],
            &[runtime_index_operand(value_id(5), 1, 4, obligation_id(4))],
            value_id(6),
            0,
            1,
        )
        .unwrap();
    direct_selector
        .read_local_projected_scalar(
            place_id(4),
            &[StructuralPathSegment::FixedIndex(0)],
            &[],
            u8_scalar,
            value_id(13),
        )
        .unwrap();

    // 4. BoundedView(8) storing direct pointer to place 3's payload ("aZcQQZ"):
    //    FixedIndex(4) -> 'Q', RuntimeIndex(5) -> 'Z'.
    direct_selector
        .byte_sequence_backing_ptr(place_id(3), TEMP1)
        .unwrap();
    direct_selector
        .store_place_u64(place_id(5), 0, TEMP1)
        .unwrap();
    direct_selector
        .read_local_projected_scalar(
            place_id(5),
            &[StructuralPathSegment::FixedIndex(4)],
            &[],
            u8_scalar,
            value_id(14),
        )
        .unwrap();
    direct_selector
        .read_local_projected_scalar(
            place_id(5),
            &[StructuralPathSegment::RuntimeIndex {
                index: value_id(2),
                obligation: obligation_id(5),
            }],
            &[runtime_index_operand(value_id(2), 1, 8, obligation_id(5))],
            u8_scalar,
            value_id(15),
        )
        .unwrap();

    #[rustfmt::skip]
    let direct_inputs = [
        (1, 2), (2, 5), (3, 6), (4, 1), (5, 3),
        (6, u64::from(b'Q')), (7, u64::from(b'Z')),
        (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0),
    ];
    #[rustfmt::skip]
    let direct_expected = [
        (8, u64::from(b'O')),
        (9, u64::from(b'e')),
        (10, u64::from(b'a')),
        (11, u64::from(b'Z')),
        (12, 6),
        (13, u64::from(b'Z')),
        (14, u64::from(b'Q')),
        (15, u64::from(b'Z')),
    ];
    assert_eval_raw_outputs(&direct_selector.code, &direct_inputs, 10, &direct_expected);

    // Phase B: Record-nested ByteSequence fields with non-zero base offsets:
    //   field 2 (Structural BoundedOwned) = "hello", mutate [1] -> 'A' (byte_offset 8+8+1 = 17),
    //   field 3 (Structural BorrowedView) = "Omega!",
    //   field 4 (inline StructuralFieldType::ByteSequence BoundedOwned) = "inline",
    //   plus scalar @u8 reference to holder.field_3[5] ('!').
    let mut field_selector = selector_with_resolver(&rows);
    field_selector.set_local_slots(&[(1, 0), (2, 8), (3, 10), (4, 12), (5, 14)]);
    field_selector.set_place_type_ids(&[
        (1, holder_type),
        (2, shared_view_type),
        (3, shared_view_type),
        (4, shared_view_type),
        (5, ref_u8_shared),
    ]);
    field_selector.set_scalar_ref_descriptors([place_id(5)]);
    field_selector.set_byte_locals([
        (place_id(2), LocalByteSequence::ViewSlot { writable: false }),
        (place_id(3), LocalByteSequence::ViewSlot { writable: false }),
        (place_id(4), LocalByteSequence::ViewSlot { writable: false }),
    ]);
    // v1=2 (idx), v2=4 (idx), v3=5 (len "hello" & idx '!' & idx 'e'), v4=6 (len "inline"), v5='A'
    // Outputs: v6..v12 (7 outputs, 12 ValueIds total <= 16)
    field_selector.set_value_type_ids(&[(5, u8_closed)]);

    assert!(!field_selector.prefix_ends_at_scalar_reference(
        place_id(1),
        &[
            StructuralPathSegment::Field(TerminalIdentityIndex(12)),
            StructuralPathSegment::RuntimeIndex {
                index: value_id(1),
                obligation: obligation_id(1),
            },
        ],
    ));

    field_selector
        .establish_byte_sequence_literal(place_id(2), b"hello")
        .unwrap();
    field_selector
        .establish_byte_sequence_literal(place_id(3), b"Omega!")
        .unwrap();
    field_selector
        .establish_byte_sequence_literal(place_id(4), b"inline")
        .unwrap();
    let owned_holder = owned_structural_arg(place_id(1));
    field_selector
        .structural_byte_sequence_field_store(&owned_holder, field_id(2), place_id(2), value_id(3))
        .unwrap();
    field_selector
        .structural_byte_view_field_store(&owned_holder, Some(field_id(3)), &[], place_id(3))
        .unwrap();
    field_selector
        .structural_byte_sequence_field_store(&owned_holder, field_id(4), place_id(4), value_id(4))
        .unwrap();
    field_selector
        .store_local_projected_scalar(
            place_id(1),
            &[
                StructuralPathSegment::Field(TerminalIdentityIndex(11)),
                StructuralPathSegment::FixedIndex(1),
            ],
            &[],
            value_id(5),
            17,
            1,
        )
        .unwrap();
    field_selector
        .read_local_projected_scalar(
            place_id(1),
            &[
                StructuralPathSegment::Field(TerminalIdentityIndex(11)),
                StructuralPathSegment::FixedIndex(1),
            ],
            &[],
            u8_scalar,
            value_id(6),
        )
        .unwrap();
    field_selector
        .read_local_projected_scalar(
            place_id(1),
            &[
                StructuralPathSegment::Field(TerminalIdentityIndex(11)),
                StructuralPathSegment::RuntimeIndex {
                    index: value_id(2),
                    obligation: obligation_id(6),
                },
            ],
            &[runtime_index_operand(value_id(2), 1, 16, obligation_id(6))],
            u8_scalar,
            value_id(7),
        )
        .unwrap();
    field_selector
        .read_local_projected_scalar(
            place_id(1),
            &[
                StructuralPathSegment::Field(TerminalIdentityIndex(12)),
                StructuralPathSegment::FixedIndex(0),
            ],
            &[],
            u8_scalar,
            value_id(8),
        )
        .unwrap();
    field_selector
        .read_local_projected_scalar(
            place_id(1),
            &[
                StructuralPathSegment::Field(TerminalIdentityIndex(12)),
                StructuralPathSegment::RuntimeIndex {
                    index: value_id(1),
                    obligation: obligation_id(7),
                },
            ],
            &[runtime_index_operand(value_id(1), 1, 6, obligation_id(7))],
            u8_scalar,
            value_id(9),
        )
        .unwrap();
    field_selector
        .read_local_projected_scalar(
            place_id(1),
            &[
                StructuralPathSegment::Field(TerminalIdentityIndex(13)),
                StructuralPathSegment::FixedIndex(0),
            ],
            &[],
            u8_scalar,
            value_id(10),
        )
        .unwrap();
    field_selector
        .read_local_projected_scalar(
            place_id(1),
            &[
                StructuralPathSegment::Field(TerminalIdentityIndex(13)),
                StructuralPathSegment::RuntimeIndex {
                    index: value_id(3),
                    obligation: obligation_id(8),
                },
            ],
            &[runtime_index_operand(value_id(3), 1, 8, obligation_id(8))],
            u8_scalar,
            value_id(11),
        )
        .unwrap();
    field_selector
        .establish_reference(
            place_id(5),
            place_id(1),
            &[
                StructuralPathSegment::Field(TerminalIdentityIndex(12)),
                StructuralPathSegment::RuntimeIndex {
                    index: value_id(3),
                    obligation: obligation_id(9),
                },
            ],
            &[runtime_index_operand(value_id(3), 1, 6, obligation_id(9))],
            false,
        )
        .unwrap();
    field_selector
        .primitive_scalar_read(value_id(12), u8_scalar, place_id(5), &[], &[])
        .unwrap();

    #[rustfmt::skip]
    let field_inputs = [
        (1, 2), (2, 4), (3, 5), (4, 6), (5, u64::from(b'A')),
        (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0),
    ];
    #[rustfmt::skip]
    let field_expected = [
        (6, u64::from(b'A')),
        (7, u64::from(b'o')),
        (8, u64::from(b'O')),
        (9, u64::from(b'e')),
        (10, u64::from(b'i')),
        (11, u64::from(b'e')),
        (12, u64::from(b'!')),
    ];
    assert_eval_raw_outputs(&field_selector.code, &field_inputs, 16, &field_expected);
}

#[test]
fn byte_sequence_indexing_negative_twins_fail_closed() {
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralFieldType, StructuralPathSegment,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    let u8_scalar = unsigned_scalar(8);
    let u16_scalar = unsigned_scalar(16);
    let (
        scalar_type,
        record_type,
        opaque_type,
        sum_type,
        ref_type,
        shared_view_type,
        bounded_owned_type,
        bounded_view_type,
    ) = (
        type_id(1),
        type_id(2),
        type_id(3),
        type_id(4),
        type_id(5),
        type_id(6),
        type_id(7),
        type_id(8),
    );
    let rows = vec![
        primitive_scalar_type(scalar_type, u8_scalar),
        no_cleanup(packed_record_type(
            record_type,
            vec![
                relevant_field(field_id(1), 10, StructuralFieldType::Scalar(u8_scalar)),
                relevant_field(
                    field_id(2),
                    11,
                    StructuralFieldType::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                        capacity: 8,
                    }),
                ),
            ],
        )),
        structural_type(opaque_type, 3, StructuralTypeShape::Opaque),
        no_cleanup(structural_type(
            sum_type,
            4,
            StructuralTypeShape::Sum {
                cases: vec![
                    case_decl(1, 20, vec![]),
                    case_decl(
                        2,
                        21,
                        vec![relevant_field(
                            field_id(3),
                            22,
                            StructuralFieldType::Scalar(u8_scalar),
                        )],
                    ),
                ],
            },
        )),
        reference_type(ref_type, record_type, StructuralAccess::SharedBorrow),
        no_cleanup(structural_type(
            shared_view_type,
            6,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }),
        )),
        no_cleanup(structural_type(
            bounded_owned_type,
            7,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity: 16 }),
        )),
        no_cleanup(structural_type(
            bounded_view_type,
            8,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
                access: Some(StructuralAccess::SharedBorrow),
                capacity: 8,
            }),
        )),
    ];

    let mut instruction_selector = selector_with_resolver(&rows);
    instruction_selector.set_local_slots(&[
        (1, 0),
        (2, 1),
        (3, 5),
        (4, 6),
        (5, 8),
        (6, 9),
        (7, 11),
        (8, 14),
    ]);
    instruction_selector.set_place_type_ids(&[
        (1, scalar_type),
        (2, record_type),
        (3, opaque_type),
        (4, sum_type),
        (5, ref_type),
        (6, shared_view_type),
        (7, bounded_owned_type),
        (8, bounded_view_type),
    ]);

    let runtime_segment = || StructuralPathSegment::RuntimeIndex {
        index: value_id(1),
        obligation: obligation_id(1),
    };
    let stride_one = [runtime_index_operand(value_id(1), 1, 8, obligation_id(1))];

    // 1. Non-indexable shapes must still fail closed for both FixedIndex and RuntimeIndex.
    for non_array_place in [1, 2, 3, 4, 5] {
        let fixed_error = instruction_selector
            .resolve_local_path(
                place_id(non_array_place),
                &[StructuralPathSegment::FixedIndex(0)],
                &[],
            )
            .unwrap_err();
        assert!(
            fixed_error.contains("Alpha FixedIndex on non-array type")
                || fixed_error.contains("invalid Alpha root shape"),
            "unexpected FixedIndex error for place {non_array_place}: {fixed_error}"
        );

        let runtime_error = instruction_selector
            .resolve_local_path(place_id(non_array_place), &[runtime_segment()], &stride_one)
            .unwrap_err();
        assert!(
            runtime_error.contains("Alpha RuntimeIndex on non-array type")
                || runtime_error.contains("invalid Alpha root shape"),
            "unexpected RuntimeIndex error for place {non_array_place}: {runtime_error}"
        );
    }

    // 2. Wrong stride on ByteSequence RuntimeIndex must fail closed across all carriers.
    for bad_stride in [0u32, 2, 4] {
        let bad_operand = [runtime_index_operand(
            value_id(1),
            bad_stride,
            8,
            obligation_id(1),
        )];
        for byte_place in [6, 7, 8] {
            let error = instruction_selector
                .resolve_local_path(place_id(byte_place), &[runtime_segment()], &bad_operand)
                .unwrap_err();
            assert!(
                error.contains("Alpha RuntimeIndex stride mismatch"),
                "unexpected wrong-stride error for place {byte_place}: {error}"
            );
        }
        let inline_error = instruction_selector
            .resolve_local_path(
                place_id(2),
                &[
                    StructuralPathSegment::Field(TerminalIdentityIndex(11)),
                    runtime_segment(),
                ],
                &bad_operand,
            )
            .unwrap_err();
        assert!(
            inline_error.contains("Alpha RuntimeIndex stride mismatch"),
            "unexpected wrong-stride error for inline byte field: {inline_error}"
        );
    }

    // 3. Out-of-bounds FixedIndex on bounded ByteSequence carriers must fail closed.
    for (place, path) in [
        (place_id(7), vec![StructuralPathSegment::FixedIndex(16)]),
        (place_id(7), vec![StructuralPathSegment::FixedIndex(17)]),
        (place_id(8), vec![StructuralPathSegment::FixedIndex(8)]),
        (
            place_id(2),
            vec![
                StructuralPathSegment::Field(TerminalIdentityIndex(11)),
                StructuralPathSegment::FixedIndex(8),
            ],
        ),
    ] {
        let error = instruction_selector
            .resolve_local_path(place, &path, &[])
            .unwrap_err();
        assert!(
            error.contains("Alpha FixedIndex out of bounds"),
            "unexpected OOB error for {place:?} {path:?}: {error}"
        );
    }

    // 4. Continuing past a byte leaf must fail closed.
    for (path, indices) in [
        (
            vec![
                StructuralPathSegment::FixedIndex(0),
                StructuralPathSegment::FixedIndex(0),
            ],
            &[][..],
        ),
        (
            vec![
                StructuralPathSegment::FixedIndex(0),
                StructuralPathSegment::Field(TerminalIdentityIndex(10)),
            ],
            &[][..],
        ),
        (
            vec![
                StructuralPathSegment::FixedIndex(0),
                StructuralPathSegment::Referent,
            ],
            &[][..],
        ),
        (
            vec![runtime_segment(), StructuralPathSegment::FixedIndex(0)],
            &stride_one[..],
        ),
    ] {
        let error = instruction_selector
            .resolve_local_path(place_id(6), &path, indices)
            .unwrap_err();
        assert!(
            error.contains("Alpha path continues past a scalar leaf"),
            "unexpected post-leaf error for {path:?}: {error}"
        );
    }

    // 5. Non-index segments directly on an inline ByteSequence field must fail closed.
    for bad_segment in [
        StructuralPathSegment::Field(TerminalIdentityIndex(10)),
        StructuralPathSegment::Case(case_id(1)),
        StructuralPathSegment::Referent,
    ] {
        assert!(
            instruction_selector
                .resolve_local_path(
                    place_id(2),
                    &[
                        StructuralPathSegment::Field(TerminalIdentityIndex(11)),
                        bad_segment,
                    ],
                    &[],
                )
                .is_err()
        );
    }

    // 6. Wrong static byte_offset on BoundedOwned store (omitting the 8-byte length header)
    //    and wrong storage scalar width on read must fail closed.
    let offset_error = instruction_selector
        .store_local_projected_scalar(
            place_id(7),
            &[StructuralPathSegment::FixedIndex(3)],
            &[],
            value_id(2),
            3,
            1,
        )
        .unwrap_err();
    assert!(
        offset_error.contains("Alpha projected scalar store offset mismatch"),
        "unexpected offset mismatch error: {offset_error}"
    );
    let width_error = instruction_selector
        .read_local_projected_scalar(
            place_id(6),
            &[StructuralPathSegment::FixedIndex(0)],
            &[],
            u16_scalar,
            value_id(2),
        )
        .unwrap_err();
    assert!(
        width_error.contains("Alpha projected scalar read storage type mismatch"),
        "unexpected scalar mismatch error: {width_error}"
    );
}
