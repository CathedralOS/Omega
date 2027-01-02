// Unit tests verifying that frame protocol effect planning records both GPR and XMM callee-save reads and writes on Windows x64.

use super::plan_frame_protocol_effects;
use calling_conventions::MachineRegister;
use machine_code::{
    FrameUnwindPlan, FrameUnwindRestore, FunctionTargetFrameLayout, OutgoingAbiFrameArea,
    ReturnAddressFrameCustody, StackProbePlan,
};
use semantic_vocabulary::MachineId;
use target::NativeTarget;

#[test]
fn plans_frame_effects_for_gpr_and_xmm_callee_saves_on_windows_x64() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let model = environment.physical().model();
    let rsp = model.view_named("rsp").unwrap().id;
    let rbx = model.view_named("rbx").unwrap().id;
    let xmm6 = model.view_named("xmm6").unwrap().id;
    let function = FunctionTargetFrameLayout {
        machine: MachineId::new(1).unwrap(),
        contains_call: false,
        stack_pointer: rsp,
        pre_call_stack_alignment: 16,
        frame_size_bytes: 40,
        red_zone_resident_bytes: 0,
        abi_stack_alignment_bytes: 16,
        outgoing_abi_area: OutgoingAbiFrameArea {
            byte_size: 0,
            shadow_bytes: 0,
        },
        local_storage_slots: Vec::new(),
        stable_address_loans: Vec::new(),
        allocated_facts: Default::default(),
        callee_save_slots: Vec::new(),
        return_address: ReturnAddressFrameCustody::CallerActivationStack {
            post_prologue_offset_bytes: 40,
            size_bytes: 8,
        },
        stack_probe: StackProbePlan {
            interval_bytes: 4_096,
            touches: 0,
        },
        unwind: FrameUnwindPlan {
            restores: vec![
                FrameUnwindRestore {
                    view: xmm6,
                    frame_offset_bytes: 16,
                    size_bytes: 16,
                },
                FrameUnwindRestore {
                    view: rbx,
                    frame_offset_bytes: 0,
                    size_bytes: 8,
                },
            ],
            released_bytes: 40,
            return_address: ReturnAddressFrameCustody::CallerActivationStack {
                post_prologue_offset_bytes: 40,
                size_bytes: 8,
            },
        },
        use_vex_xmm_saves: false,
        aarch64_dit_save_offset_bytes: None,
    };
    let effects = plan_frame_protocol_effects(&function, &environment, None).unwrap();
    assert!(effects.registers_read().contains(MachineRegister::X86Rbx));
    assert!(effects.registers().contains(MachineRegister::X86Rbx));
    assert!(
        effects
            .registers_read()
            .contains(MachineRegister::X86Xmm(6))
    );
    assert!(effects.registers().contains(MachineRegister::X86Xmm(6)));
}
