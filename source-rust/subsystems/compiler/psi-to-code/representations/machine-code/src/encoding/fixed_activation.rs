// Read-only native wrapper and split-stack switch stub records issued for authenticated fixed-activation calls.

use semantic_vocabulary::MachineId;
use target_vocabulary::NormalizedForeignCallBinding;

/// Encoded stack-switch stub redirecting a `may_suspend -> !may_suspend`
/// internal call onto borrowed execution backing when running under `Split`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedSplitSwitchStub {
    pub caller: MachineId,
    pub callee: MachineId,
    pub bytes: Vec<u8>,
    pub direct_jump: usize, // Byte offset of the direct-path jump relocation within `bytes`.
    pub switched_call: usize, // Byte offset of the switched-stack call relocation within `bytes`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedFixedActivationCall<Origin> {
    physical_identity: [u8; 32],
    frame: std::sync::Arc<crate::TargetFrameLayoutPlan>,
    binding: NormalizedForeignCallBinding,
    bytes: Vec<u8>,
    worker_call: Option<(usize, MachineId)>, // `(rel32_offset, worker_machine)` when the wrapper calls a regular worker.
    split_switch_stubs: Vec<EncodedSplitSwitchStub>,
    caller_stack_bytes: u64,
    // `fn(Origin) -> Origin` keeps `Origin` invariant without owning a value or imposing `Send`/`Sync`/drop bounds.
    origin: std::marker::PhantomData<fn(Origin) -> Origin>,
}

impl<Origin> EncodedFixedActivationCall<Origin> {
    pub fn from_encoder(
        _origin: Origin,
        physical_identity: [u8; 32],
        frame: std::sync::Arc<crate::TargetFrameLayoutPlan>,
        binding: NormalizedForeignCallBinding,
        bytes: Vec<u8>,
        worker_call: Option<(usize, MachineId)>,
        split_switch_stubs: Vec<EncodedSplitSwitchStub>,
        caller_stack_bytes: u64,
    ) -> Self {
        Self {
            physical_identity,
            frame,
            binding,
            bytes,
            worker_call,
            split_switch_stubs,
            caller_stack_bytes,
            origin: std::marker::PhantomData,
        }
    }
    pub fn physical_identity(&self) -> [u8; 32] {
        self.physical_identity
    }
    pub fn frame(&self) -> &std::sync::Arc<crate::TargetFrameLayoutPlan> {
        &self.frame
    }
    pub fn binding(&self) -> &NormalizedForeignCallBinding {
        &self.binding
    }
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    /// Offset of the rel32 field in the wrapper image and the regular worker it targets.
    pub fn worker_call(&self) -> Option<(usize, MachineId)> {
        self.worker_call
    }
    pub fn split_switch_stubs(&self) -> &[EncodedSplitSwitchStub] {
        &self.split_switch_stubs
    }
    pub fn caller_stack_bytes(&self) -> u64 {
        self.caller_stack_bytes
    }
}
