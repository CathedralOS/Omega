// Unit tests for `vectors/structure_transpose.rs`: memory-staged AArch64
// `ld3`/`ld4`/`st3`/`st4` transposes become register forms, and every
// aliasing or ordering hazard keeps the staged form.

use super::*;
use crate::selected_rewrites::vector_promotion::structure_transpose::promote_structure_transposes;
use SelectedInstructionKind as Kind;

/// Builds a single-block AArch64 function one instruction at a time.
struct TransposeFixture {
    environment: ValidatedTargetRegisterEnvironment,
    instructions: Vec<SelectedInstruction>,
    registers: Vec<VirtualRegister>,
    slots: Vec<SelectedLocalStorageSlot>,
}

impl TransposeFixture {
    fn new() -> Self {
        Self {
            environment: register_environment::baseline_target_register_environment(
                NativeTarget::linux_arm64(),
            )
            .unwrap(),
            instructions: Vec::new(),
            registers: Vec::new(),
            slots: Vec::new(),
        }
    }

    fn slot(&mut self, place: u64, byte_size: u32) -> LocalStorageSlotId {
        let slot = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(place).unwrap(),
            place: semantic_vocabulary::PlaceId::new(place).unwrap(),
        };
        self.slots.push(SelectedLocalStorageSlot {
            id: slot,
            byte_size,
            alignment: 16,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });
        slot
    }

    fn register(
        &mut self,
        class: register_model::RegisterClassId,
        vector: bool,
    ) -> VirtualRegisterId {
        let id = VirtualRegisterId(self.registers.len() as u32);
        let index = self.registers.len();
        self.registers.push(VirtualRegister {
            id,
            scalar_type: if vector {
                packed_vector_scalar_type()
            } else {
                i64_ty()
            },
            class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(index as u64 + 1).unwrap(),
                parameter_index: index,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        id
    }

    fn gpr_class(&self) -> register_model::RegisterClassId {
        let keys = self.environment.selected_keys();
        self.environment
            .constraint(keys.frame_address.unwrap())
            .unwrap()
            .operands[0]
            .class
    }

    fn vector_class(&self) -> register_model::RegisterClassId {
        let keys = self.environment.selected_keys();
        self.environment
            .constraint(keys.packed_store_128.unwrap())
            .unwrap()
            .operands[1]
            .class
    }

    fn pointer(&mut self) -> VirtualRegisterId {
        let class = self.gpr_class();
        self.register(class, false)
    }

    fn vector(&mut self) -> VirtualRegisterId {
        let class = self.vector_class();
        self.register(class, true)
    }

    fn emit(
        &mut self,
        kind: SelectedInstructionKind,
        key: register_model::RegisterConstraintKey,
        operands: &[VirtualRegisterId],
    ) -> SelectedInstructionId {
        let id = SelectedInstructionId(self.instructions.len() as u32);
        let row = self.environment.constraint(key).unwrap();
        self.instructions.push(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: cleanup::make_operands(row, operands).into(),
            implicit_uses: row.implicit_uses.as_slice().into(),
            implicit_defs: row.implicit_defs.as_slice().into(),
            clobbers: row.clobbers.as_slice().into(),
            provenance: Default::default(),
        });
        id
    }

    fn frame_address(&mut self, slot: LocalStorageSlotId) -> VirtualRegisterId {
        let pointer = self.pointer();
        let key = self.environment.selected_keys().frame_address.unwrap();
        self.emit(
            Kind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset: 0,
            },
            key,
            &[pointer],
        );
        pointer
    }

    fn load_128(&mut self, pointer: VirtualRegisterId, byte_offset: u32) -> VirtualRegisterId {
        let value = self.vector();
        let key = self.environment.selected_keys().packed_load_128.unwrap();
        self.emit(Kind::PackedLoad128 { byte_offset }, key, &[pointer, value]);
        value
    }

    fn store_128(
        &mut self,
        pointer: VirtualRegisterId,
        byte_offset: u32,
        value: VirtualRegisterId,
    ) {
        let key = self.environment.selected_keys().packed_store_128.unwrap();
        self.emit(Kind::PackedStore128 { byte_offset }, key, &[pointer, value]);
    }

    fn store_64(&mut self, pointer: VirtualRegisterId, byte_offset: u32, value: VirtualRegisterId) {
        let key = self.environment.selected_keys().store.unwrap();
        self.emit(
            Kind::Store {
                byte_offset,
                byte_size: 8,
            },
            key,
            &[pointer, value],
        );
    }

    fn deinterleave_3(&mut self, source: VirtualRegisterId, staging: VirtualRegisterId) {
        let key = self
            .environment
            .selected_keys()
            .packed_deinterleave3_u8x16
            .unwrap();
        self.emit(Kind::PackedDeinterleave3U8x16, key, &[source, staging]);
    }

    fn interleave_4(&mut self, staging: VirtualRegisterId, destination: VirtualRegisterId) {
        let key = self
            .environment
            .selected_keys()
            .packed_interleave4_u8x16
            .unwrap();
        self.emit(Kind::PackedInterleave4U8x16, key, &[staging, destination]);
    }

    /// Run the transpose pass and the same forwarding / dead-store cleanup
    /// `promote_function` runs after it. `escaping` slots are withheld from
    /// the non-escaping set, as `analyze_non_escaping_slots` would.
    fn run(self, escaping: &[LocalStorageSlotId], cleanup_after: bool) -> (SelectedFunction, bool) {
        let keys = self.environment.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &self.environment).unwrap();
        let mut slot_sizes = SlotMap::new();
        let mut non_escaping = FlatSet::new();
        for slot in &self.slots {
            slot_sizes.insert(slot.id, slot.byte_size as usize);
            if !escaping.contains(&slot.id) {
                non_escaping.insert(slot.id);
            }
        }
        let terminator = SelectedInstructionId(self.instructions.len() as u32 + 100);
        let mut function = base_function(
            self.slots,
            self.registers,
            self.instructions,
            terminator,
            keys.return_unit,
        );
        let changed = promote_structure_transposes(
            &mut function,
            &self.environment,
            &packed_keys,
            &non_escaping,
            &FlatMap::new(),
            |_| false,
        );
        if changed && cleanup_after {
            cleanup::dce_and_copy_prop(
                &mut function,
                &slot_sizes,
                &non_escaping,
                &FlatMap::new(),
                |_| false,
                |_| false,
            );
        }
        (function, changed)
    }
}

fn kinds(function: &SelectedFunction) -> Vec<SelectedInstructionKind> {
    function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect()
}

fn find(
    function: &SelectedFunction,
    kind: SelectedInstructionKind,
) -> Option<&SelectedInstruction> {
    function.blocks[0]
        .instructions
        .iter()
        .find(|instruction| instruction.kind == kind)
}

fn operand_registers(instruction: &SelectedInstruction) -> Vec<VirtualRegisterId> {
    instruction
        .operands
        .iter()
        .map(|operand| operand.virtual_register)
        .collect()
}

/// `vld3q_u8` + `vst4q_u8_lanes` as the hardware library lowers it: deinterleave
/// into a staging slot, read three planes, spill them plus alpha into a planes
/// slot, interleave into a second staging slot, then copy that to `destination`.
struct RgbToRgbaFixture {
    fixture: TransposeFixture,
    source: VirtualRegisterId,
    destination: VirtualRegisterId,
    alpha: VirtualRegisterId,
    planes_slot: LocalStorageSlotId,
    interleaved_slot: LocalStorageSlotId,
    planes_pointer: VirtualRegisterId,
    interleaved_pointer: VirtualRegisterId,
}

fn rgb_to_rgba_fixture(
    between_planes_and_interleave: impl FnOnce(&mut RgbToRgbaFixture),
) -> RgbToRgbaFixture {
    let mut fixture = TransposeFixture::new();
    let source = fixture.pointer();
    let destination = fixture.pointer();
    let alpha = fixture.vector();
    let deinterleaved_slot = fixture.slot(1, 48);
    let planes_slot = fixture.slot(2, 64);
    let interleaved_slot = fixture.slot(3, 64);
    let deinterleaved_pointer = fixture.frame_address(deinterleaved_slot);
    fixture.deinterleave_3(source, deinterleaved_pointer);
    let red = fixture.load_128(deinterleaved_pointer, 0);
    let green = fixture.load_128(deinterleaved_pointer, 16);
    let blue = fixture.load_128(deinterleaved_pointer, 32);
    let planes_pointer = fixture.frame_address(planes_slot);
    fixture.store_128(planes_pointer, 0, red);
    fixture.store_128(planes_pointer, 16, green);
    fixture.store_128(planes_pointer, 32, blue);
    fixture.store_128(planes_pointer, 48, alpha);
    let mut state = RgbToRgbaFixture {
        fixture,
        source,
        destination,
        alpha,
        planes_slot,
        interleaved_slot,
        planes_pointer,
        interleaved_pointer: VirtualRegisterId(0),
    };
    between_planes_and_interleave(&mut state);
    let interleaved_pointer = state.fixture.frame_address(interleaved_slot);
    state.interleaved_pointer = interleaved_pointer;
    state
        .fixture
        .interleave_4(state.planes_pointer, interleaved_pointer);
    for chunk in 0..4_u32 {
        let copied = state.fixture.load_128(interleaved_pointer, chunk * 16);
        state.fixture.store_128(destination, chunk * 16, copied);
    }
    state
}

#[test]
fn staged_rgb_to_rgba_runs_as_direct_ld3_and_st4_with_no_stack_access() {
    let state = rgb_to_rgba_fixture(|_| {});
    let (source, destination, alpha) = (state.source, state.destination, state.alpha);
    let (function, changed) = state.fixture.run(&[], true);
    assert!(changed);
    let all_kinds = kinds(&function);
    let load = find(&function, Kind::PackedDeinterleave3U8x16MemToRegs)
        .unwrap_or_else(|| panic!("expected ld3 register form: {all_kinds:?}"));
    let store = find(&function, Kind::PackedInterleave4U8x16RegsToMem)
        .unwrap_or_else(|| panic!("expected st4 register form: {all_kinds:?}"));
    let load_registers = operand_registers(load);
    let store_registers = operand_registers(store);
    assert_eq!(load_registers[0], source, "ld3 reads the caller's source");
    assert_eq!(
        store_registers[0], destination,
        "st4 writes the copy-out destination"
    );
    assert_eq!(
        &store_registers[1..4],
        &load_registers[1..4],
        "st4 planes 0..2 are the ld3 registers"
    );
    assert_eq!(
        store_registers[4], alpha,
        "st4 plane 3 is the alpha register"
    );
    assert!(
        !all_kinds.iter().any(|kind| matches!(
            kind,
            Kind::PackedLoad128 { .. }
                | Kind::PackedStore128 { .. }
                | Kind::PackedDeinterleave3U8x16
                | Kind::PackedInterleave4U8x16
        )),
        "no staged transpose or stack round-trip may remain: {all_kinds:?}"
    );
}

#[test]
fn escaping_staging_slots_keep_the_memory_transposes() {
    let state = rgb_to_rgba_fixture(|_| {});
    let escaping = [state.planes_slot, state.interleaved_slot];
    let fixture = state.fixture;
    // The deinterleave staging slot escapes too.
    let deinterleaved = fixture.slots[0].id;
    let mut all_escaping = escaping.to_vec();
    all_escaping.push(deinterleaved);
    let (function, changed) = fixture.run(&all_escaping, false);
    assert!(!changed);
    let all_kinds = kinds(&function);
    assert!(all_kinds.contains(&Kind::PackedDeinterleave3U8x16));
    assert!(all_kinds.contains(&Kind::PackedInterleave4U8x16));
}

#[test]
fn partial_overwrite_of_a_plane_reloads_that_plane_from_the_stack() {
    // A 64-bit store into the alpha plane's low half after the vector store
    // means no single register holds plane 3 any more.
    let state = rgb_to_rgba_fixture(|state| {
        let general = state.fixture.pointer();
        let planes_pointer = state.planes_pointer;
        state.fixture.store_64(planes_pointer, 48, general);
    });
    let (planes_pointer, alpha) = (state.planes_pointer, state.alpha);
    let (function, changed) = state.fixture.run(&[], false);
    assert!(changed);
    let store = find(&function, Kind::PackedInterleave4U8x16RegsToMem).unwrap();
    let alpha_operand = store.operands[4].virtual_register;
    assert_ne!(
        alpha_operand, alpha,
        "a stale alpha register must not be forwarded"
    );
    let reload = function.blocks[0]
        .instructions
        .iter()
        .find(|instruction| {
            instruction.kind == (Kind::PackedLoad128 { byte_offset: 48 })
                && instruction.operands[1].virtual_register == alpha_operand
        })
        .expect("plane 3 is reloaded from the planes slot");
    assert_eq!(reload.operands[0].virtual_register, planes_pointer);
}

#[test]
fn whole_gpr_pair_plane_is_combined_in_registers() {
    // Alpha written as two 64-bit GPR halves becomes one `PackedFromGpr64Pair`.
    let state = rgb_to_rgba_fixture(|state| {
        let low = state.fixture.pointer();
        let high = state.fixture.pointer();
        let planes_pointer = state.planes_pointer;
        state.fixture.store_64(planes_pointer, 48, low);
        state.fixture.store_64(planes_pointer, 56, high);
    });
    let (function, changed) = state.fixture.run(&[], false);
    assert!(changed);
    let combine = find(&function, Kind::PackedFromGpr64Pair).expect("GPR halves are combined");
    let store = find(&function, Kind::PackedInterleave4U8x16RegsToMem).unwrap();
    assert_eq!(
        store.operands[4].virtual_register,
        combine.operands[2].virtual_register
    );
}

#[test]
fn staging_slot_with_another_reader_keeps_the_copy_out() {
    let mut state = rgb_to_rgba_fixture(|_| {});
    // A later read of the interleaved staging slot observes its bytes, so the
    // interleave must keep writing it.
    let interleaved_pointer = state.interleaved_pointer;
    let destination = state.destination;
    let extra = state.fixture.load_128(interleaved_pointer, 0);
    state.fixture.store_128(destination, 64, extra);
    let (function, changed) = state.fixture.run(&[], false);
    assert!(changed);
    let store = find(&function, Kind::PackedInterleave4U8x16RegsToMem).unwrap();
    assert_eq!(
        store.operands[0].virtual_register, interleaved_pointer,
        "the interleave still targets its staging slot"
    );
}

#[test]
fn memory_write_inside_the_copy_out_keeps_the_staging_slot() {
    let mut fixture = TransposeFixture::new();
    let destination = fixture.pointer();
    let other = fixture.pointer();
    let general = fixture.pointer();
    let planes: Vec<_> = (0..4).map(|_| fixture.vector()).collect();
    let planes_slot = fixture.slot(2, 64);
    let interleaved_slot = fixture.slot(3, 64);
    let planes_pointer = fixture.frame_address(planes_slot);
    for (chunk, &plane) in planes.iter().enumerate() {
        fixture.store_128(planes_pointer, chunk as u32 * 16, plane);
    }
    let interleaved_pointer = fixture.frame_address(interleaved_slot);
    fixture.interleave_4(planes_pointer, interleaved_pointer);
    for chunk in 0..4_u32 {
        let copied = fixture.load_128(interleaved_pointer, chunk * 16);
        fixture.store_128(destination, chunk * 16, copied);
        if chunk == 1 {
            // `other` may alias `destination`; moving the st4 past it would
            // reorder two writes to the same bytes.
            fixture.store_64(other, 0, general);
        }
    }
    let (function, changed) = fixture.run(&[], false);
    assert!(changed);
    let store = find(&function, Kind::PackedInterleave4U8x16RegsToMem).unwrap();
    assert_eq!(store.operands[0].virtual_register, interleaved_pointer);
    assert_eq!(
        &operand_registers(store)[1..],
        planes.as_slice(),
        "planes still forward from their vector stores"
    );
}

#[test]
fn copy_out_into_the_staging_slot_itself_is_refused() {
    let mut fixture = TransposeFixture::new();
    let planes: Vec<_> = (0..4).map(|_| fixture.vector()).collect();
    let planes_slot = fixture.slot(2, 64);
    let interleaved_slot = fixture.slot(3, 128);
    let planes_pointer = fixture.frame_address(planes_slot);
    for (chunk, &plane) in planes.iter().enumerate() {
        fixture.store_128(planes_pointer, chunk as u32 * 16, plane);
    }
    let interleaved_pointer = fixture.frame_address(interleaved_slot);
    fixture.interleave_4(planes_pointer, interleaved_pointer);
    // Copy the staged bytes to the upper half of the same slot: the
    // destination aliases the staging slot, so coalescing would be unsound.
    let upper_half = fixture.pointer();
    let key = fixture.environment.selected_keys().address_offset.unwrap();
    fixture.emit(
        Kind::AddressOffset { byte_offset: 64 },
        key,
        &[interleaved_pointer, upper_half],
    );
    for chunk in 0..4_u32 {
        let copied = fixture.load_128(interleaved_pointer, chunk * 16);
        fixture.store_128(upper_half, chunk * 16, copied);
    }
    let (function, changed) = fixture.run(&[], false);
    assert!(changed);
    let store = find(&function, Kind::PackedInterleave4U8x16RegsToMem).unwrap();
    assert_eq!(store.operands[0].virtual_register, interleaved_pointer);
}

#[test]
fn x86_targets_are_left_untouched() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let Some(packed_keys) = PackedRegKeys::from_keys(&keys, &environment) else {
        return;
    };
    let mut function = base_function(
        vec![],
        vec![],
        vec![],
        SelectedInstructionId(0),
        keys.return_unit,
    );
    assert!(!promote_structure_transposes(
        &mut function,
        &environment,
        &packed_keys,
        &FlatSet::new(),
        &FlatMap::new(),
        |_| false,
    ));
}
