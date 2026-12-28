// Control-block register layouts and transfer/call recipes for hosted x86-64 and AArch64 fixed activations.
use calling_conventions::{CallingPolicy, MachineRegister};
pub use target_vocabulary::FixedActivationAction;

/// A SysV caller can keep these registers live across a call. Each side of
/// the transfer needs its own saved values and floating-point controls.
pub const SAVED_REGISTERS: [MachineRegister; 7] = [
    MachineRegister::X86Rsp,
    MachineRegister::X86Rbx,
    MachineRegister::X86Rbp,
    MachineRegister::X86R12,
    MachineRegister::X86R13,
    MachineRegister::X86R14,
    MachineRegister::X86R15,
];
/// Microsoft x64 callee-saved GPRs (plus RSP).
pub const WIN64_SAVED_GPRS: [MachineRegister; 9] = [
    MachineRegister::X86Rsp,
    MachineRegister::X86Rbx,
    MachineRegister::X86Rbp,
    MachineRegister::X86Rdi,
    MachineRegister::X86Rsi,
    MachineRegister::X86R12,
    MachineRegister::X86R13,
    MachineRegister::X86R14,
    MachineRegister::X86R15,
];
/// AArch64 callee-saved GPRs x19..=x29 plus link register x30 (SP is stored first at +0).
/// Platform register x18 is deliberately untouched.
pub const AARCH64_SAVED_GPRS: [u8; 12] = [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30];
/// AArch64 callee-saved floating-point registers d8..=d15.
pub const AARCH64_SAVED_D_REGS: [u8; 8] = [8, 9, 10, 11, 12, 13, 14, 15];

const WORD: u32 = 8;
pub const MXCSR: u32 = SAVED_REGISTERS.len() as u32 * WORD;
pub const X87_CONTROL: u32 = MXCSR + 4;
const CONTEXT_BYTES: u32 = MXCSR + WORD;

// Default SysV x86-64 offsets from the start of the exclusive retained byte loan.
pub const CALLER_CONTEXT: u32 = 0;
pub const WORKER_CONTEXT: u32 = CALLER_CONTEXT + CONTEXT_BYTES;
pub const BACKING_LENGTH: u32 = WORKER_CONTEXT + CONTEXT_BYTES;
pub const PENDING_PUBLICATION: u32 = BACKING_LENGTH + WORD;
pub const REPLY_DESTINATION: u32 = PENDING_PUBLICATION + WORD;
pub const REPLY_TYPE: u32 = REPLY_DESTINATION + WORD;
pub const REPLY_SIZE: u32 = REPLY_TYPE + WORD;
pub const PHASE: u32 = REPLY_SIZE + WORD;
pub const BACKING_BASE: u32 = PHASE + WORD;
pub const LEASE_PAYLOAD: u32 = BACKING_BASE + WORD;
pub const LEASE_TAG: u32 = LEASE_PAYLOAD + WORD;
pub const EXECUTION_STACK_TOP: u32 = LEASE_TAG + WORD;
pub const CONTROL_BYTES: u32 = EXECUTION_STACK_TOP + WORD;

/// Target-specific control-block layout inside the aligned activation header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedControlLayout {
    pub caller_context: u32,
    pub worker_context: u32,
    pub backing_length: u32,
    pub pending_publication: u32,
    pub reply_destination: u32,
    pub reply_type: u32,
    pub reply_size: u32,
    pub phase: u32,
    pub backing_base: u32,
    pub lease_payload: u32,
    pub lease_tag: u32,
    pub execution_stack_top: u32,
    pub control_bytes: u32,
    /// Offset within a context block for MXCSR (x86-64) or FPCR (AArch64).
    pub fp_control_offset: u32,
    /// Offset within a context block for XMM6..15 (Win64, 16-byte aligned) or D8..15 (AArch64).
    pub vector_offset: u32,
}

impl FixedControlLayout {
    pub const fn for_target(target: target::NativeTarget) -> Self {
        let (context_bytes, fp_control_offset, vector_offset) =
            match CallingPolicy::native_for_target(target) {
                CallingPolicy::SystemVAMD64 => (CONTEXT_BYTES, MXCSR, 0),
                CallingPolicy::MicrosoftX64 => {
                    // 9 GPRs (72B) + MXCSR(4B) + X87(2B) + 2B pad = 80B (16B-aligned)
                    // + 10 * 16B (xmm6..xmm15) = 240B.
                    let mxcsr = WIN64_SAVED_GPRS.len() as u32 * WORD;
                    let xmm = mxcsr + WORD; // 80 (multiple of 16)
                    (xmm + 10 * 16, mxcsr, xmm)
                }
                CallingPolicy::Aapcs64
                | CallingPolicy::DarwinAapcs64
                | CallingPolicy::LinuxSyscallAarch64 => {
                    // SP (8B) + 12 GPRs x19..=x30 (96B) = 104B
                    // + 8 D-regs d8..=d15 (64B) = 168B + FPCR (8B) = 176B (multiple of 16).
                    let d_regs = (1 + AARCH64_SAVED_GPRS.len() as u32) * WORD;
                    let fpcr = d_regs + AARCH64_SAVED_D_REGS.len() as u32 * WORD;
                    (fpcr + WORD, fpcr, d_regs)
                }
                CallingPolicy::LinuxSyscallX86_64 => (CONTEXT_BYTES, MXCSR, 0),
                CallingPolicy::RiscvLp64d
                | CallingPolicy::LinuxSyscallRiscv64
                | CallingPolicy::Alpha
                | CallingPolicy::Wasm32Core
                | CallingPolicy::Wasm64Core
                | CallingPolicy::WasmCanonicalAbi => (0, 0, 0),
            };
        let caller_context = 0;
        let worker_context = caller_context + context_bytes;
        let backing_length = worker_context + context_bytes;
        let pending_publication = backing_length + WORD;
        let reply_destination = pending_publication + WORD;
        let reply_type = reply_destination + WORD;
        let reply_size = reply_type + WORD;
        let phase = reply_size + WORD;
        let backing_base = phase + WORD;
        let lease_payload = backing_base + WORD;
        let lease_tag = lease_payload + WORD;
        let execution_stack_top = lease_tag + WORD;
        let control_bytes = execution_stack_top + WORD;
        Self {
            caller_context,
            worker_context,
            backing_length,
            pending_publication,
            reply_destination,
            reply_type,
            reply_size,
            phase,
            backing_base,
            lease_payload,
            lease_tag,
            execution_stack_top,
            control_bytes,
            fp_control_offset,
            vector_offset,
        }
    }
}

#[repr(u8)]
#[derive(Clone, Copy)]
pub enum Phase {
    Ready = 0,
    Running = 1,
    Parked = 2,
    Finished = 3,
    Leased = 4,
}

/// The fixed worker runs on the stack its physical frame planner measured.
/// Its linked entry accepts the owner's address and writes back the result.
pub type FixedTransferPlan<Origin> = crate::PhysicalRecipe<Origin, FixedTransfer>;

/// One call edge from a suspending (`may_suspend`) frame into a non-suspending
/// callee that switches to borrowed execution backing under `Split`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SplitSwitchSite {
    pub caller: semantic_vocabulary::MachineId,
    pub callee: semantic_vocabulary::MachineId,
    pub outgoing_copy_bytes: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FixedTransfer {
    pub target: target::NativeTarget,
    pub psi: terminal_psi::TerminalPsiIdentity,
    pub storage: terminal_psi::TerminalActivationStorage,
    pub worker: semantic_vocabulary::MachineId,
    pub root_may_suspend: bool,
    pub stack_top: u32, // Initial worker stack-top offset within the activation backing.
    pub alignment: u32, // Required alignment for the activation backing region.
    pub execution_stack_bytes: u32, // Borrowed execution stack size required under `Split` storage.
    pub execution_alignment: u32, // Required alignment for the borrowed execution stack.
    pub argument_offset: u32, // Byte offset of the marshaled worker arguments in backing.
    pub argument_bytes: u32,
    pub result_offset: u32, // Byte offset where the worker writes its return payload.
    pub result_bytes: u32,
    pub job: post_allocation_machine::adapters::AdapterInstructions,
    pub split_switches: Vec<SplitSwitchSite>,
}

impl<Origin> FixedTransferPlan<Origin> {
    pub fn transfer(&self) -> &FixedTransfer {
        &self.instructions
    }
}

/// The post-call sequences differ when the core operation returns a tagged
/// outcome: `zero` is Returned (step) or Rejected/Mismatch (prepare/resume),
/// `nonzero` is Parked (step) or Ready (prepare/resume), and `rejected` is the
/// third outcome (`2`) when `step_split` refuses undersized execution backing.
pub struct FixedCall<Origin> {
    pub target: target::NativeTarget,
    pub physical_identity: [u8; 32],
    pub frame: std::sync::Arc<machine_code::TargetFrameLayoutPlan>,
    pub binding: target_vocabulary::NormalizedForeignCallBinding,
    pub before: post_allocation_machine::adapters::AdapterInstructions,
    pub zero: post_allocation_machine::adapters::AdapterInstructions,
    pub nonzero: Option<post_allocation_machine::adapters::AdapterInstructions>,
    pub rejected: Option<post_allocation_machine::adapters::AdapterInstructions>,
    pub finish: post_allocation_machine::adapters::AdapterInstructions,
    pub transfer: Option<FixedTransferPlan<Origin>>,
    pub entry_bridge: Option<crate::native_entry_bridge::NativeEntryBridgePlan<Origin>>,
    pub caller_stack_bytes: u64,
}

pub type FixedCallPlan<Origin> = crate::PhysicalRecipe<Origin, FixedCall<Origin>>;
impl<Origin> FixedCallPlan<Origin> {
    pub fn call(&self) -> &FixedCall<Origin> {
        &self.instructions
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use target::TargetProfile;

    #[test]
    fn fixed_control_layout_matches_all_hosted_target_abis() {
        let sysv = FixedControlLayout::for_target(TargetProfile::LinuxX64.native_target());
        assert_eq!(sysv.worker_context, 64);
        assert_eq!(sysv.backing_length, 128);
        assert_eq!(sysv.control_bytes, CONTROL_BYTES);
        assert_eq!(sysv.control_bytes, 208);
        assert_eq!(sysv.fp_control_offset, MXCSR);
        assert_eq!(sysv.vector_offset, 0);

        let win64 = FixedControlLayout::for_target(TargetProfile::WindowsX64.native_target());
        assert_eq!(win64.worker_context, 240);
        assert_eq!(win64.backing_length, 480);
        assert_eq!(win64.control_bytes, 560);
        assert_eq!(win64.fp_control_offset, 72);
        assert_eq!(win64.vector_offset, 80);
        assert_eq!(win64.vector_offset % 16, 0);

        let aarch64_layout =
            FixedControlLayout::for_target(TargetProfile::MacosArm64.native_target());
        assert_eq!(aarch64_layout.worker_context, 176);
        assert_eq!(aarch64_layout.backing_length, 352);
        assert_eq!(aarch64_layout.control_bytes, 432);
        assert_eq!(aarch64_layout.vector_offset, 104);
        assert_eq!(aarch64_layout.fp_control_offset, 168);
    }
}
