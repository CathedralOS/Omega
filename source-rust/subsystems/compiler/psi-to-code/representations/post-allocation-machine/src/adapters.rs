// Support module defining physical adapter operations and deriving their register and machine-state effects.

use calling_conventions::MachineRegister;
use target::Architecture;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdapterInstructions {
    pub architecture: Architecture,
    pub operations: Vec<AdapterOperation>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdapterOperation {
    Frame {
        bytes: u32,
        interval: u64,
        touches: u32,
        enter: bool,
    },
    FrameMemory {
        register: MachineRegister,
        offset: u32,
        size: u8,
        load: bool,
        scratch: MachineRegister,
    },
    PointerMemory {
        register: MachineRegister,
        base: MachineRegister,
        offset: u32,
        size: u8,
        load: bool,
    },
    FrameAddress {
        register: MachineRegister,
        offset: u32,
    },
    AlignedFrameAddress {
        register: MachineRegister,
        offset: u32,
        alignment: u16,
        member: u32,
    },
    Constant {
        register: MachineRegister,
        value: u64,
    },
    SignExtend {
        register: MachineRegister,
        bits: u16,
    },
    Call,
    Return,
    InterruptReturn,
    ClearDirection,
    SaveFloatingControl {
        offset: u32,
        scratch: MachineRegister,
        address_scratch: MachineRegister,
    },
    InstallCanonicalFloatingControl {
        offset: u32,
        scratch: MachineRegister,
    },
    RestoreFloatingControl {
        offset: u32,
        scratch: MachineRegister,
        address_scratch: MachineRegister,
    },
    X86PushPop {
        register: u8,
        pop: bool,
    },
    X86AdjustStack {
        amount: u8,
        subtract: bool,
    },
    X86RequireEqual {
        register: MachineRegister,
        value: u8,
    },
    X86IncrementChecked {
        register: MachineRegister,
    },
    X86DescriptorStore {
        offset: u32,
        table: X86DescriptorTable,
    },
    X86CompareEax {
        value: u32,
    },
    X86Require(X86Condition),
    X86Stop,
    X86Fixed(X86AdapterTemplate),
    X86Scalar32(Scalar32Operation),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86DescriptorTable {
    Global,
    Interrupt,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86Condition {
    Equal,
    NotEqual,
    UnsignedLessOrEqual,
}

/// Physical operands are settled before encoding, including the 32-bit width.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scalar32Operation {
    Move {
        destination: MachineRegister,
        source: MachineRegister,
    },
    Or {
        destination: MachineRegister,
        source: MachineRegister,
    },
    And {
        register: MachineRegister,
        value: u32,
    },
    ShiftLeft {
        register: MachineRegister,
        bits: u8,
    },
    Compare {
        register: MachineRegister,
        value: u32,
    },
    Test {
        register: MachineRegister,
        value: u32,
    },
    ByteSwap {
        register: MachineRegister,
    },
}

// Each fixed template is a declared, operand-free instruction sequence. Variable
// register numbers, offsets and constants use the typed operations above.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86AdapterTemplate {
    AlignStack,
    MaskAndTestIst,
    ShiftHighGateAddress,
    MergeMiddleGateAddress,
    MergeLowGateAddress,
    ReadTaskSelector,
    TestSelectorAlignment,
    TestSelectorNonzero,
    SelectorLimit,
    CompareDescriptorLimit,
    AddDescriptorBase,
    HighDescriptorBase,
    MergeDescriptorBase,
    FinishDescriptorBase,
    LoadIstTop,
    LoadIstRoot,
    CompareActiveRoot,
    CompareProvider,
}

impl AdapterInstructions {
    pub fn new(architecture: Architecture) -> Self {
        Self {
            architecture,
            operations: Vec::new(),
        }
    }

    pub fn push(&mut self, operation: AdapterOperation) {
        self.operations.push(operation);
    }

    pub fn frame(&mut self, bytes: u32, interval: u64, touches: u32, enter: bool) {
        self.push(AdapterOperation::Frame {
            bytes,
            interval,
            touches,
            enter,
        });
    }
}
struct Effects {
    reads: Vec<MachineRegister>,
    writes: Vec<MachineRegister>,
    used: calling_conventions::MachineStateSet,
    clobbered: calling_conventions::MachineStateSet,
}

impl Effects {
    fn with_capacity(operations: usize) -> Self {
        Self {
            reads: Vec::with_capacity(operations.saturating_mul(2)),
            writes: Vec::with_capacity(operations.saturating_mul(2)),
            used: calling_conventions::MachineStateSet::empty(),
            clobbered: calling_conventions::MachineStateSet::empty(),
        }
    }
    fn read(&mut self, register: MachineRegister) {
        self.reads.push(register);
        if register == MachineRegister::X86Rsp {
            self.use_state(calling_conventions::MachineState::StackPointer);
        }
    }
    fn write(&mut self, register: MachineRegister) {
        self.writes.push(register);
        if register == MachineRegister::X86Rsp {
            self.clobber(calling_conventions::MachineState::StackPointer);
        }
    }
    fn use_state(&mut self, state: calling_conventions::MachineState) {
        self.used = self
            .used
            .union(calling_conventions::MachineStateSet::new([state]));
    }
    fn clobber(&mut self, state: calling_conventions::MachineState) {
        self.clobbered = self
            .clobbered
            .union(calling_conventions::MachineStateSet::new([state]));
    }
    fn stack(&mut self, architecture: Architecture, write: bool) {
        self.use_state(calling_conventions::MachineState::StackPointer);
        if architecture == Architecture::X86_64 {
            self.read(MachineRegister::X86Rsp);
        }
        if write {
            self.clobber(calling_conventions::MachineState::StackPointer);
            if architecture == Architecture::X86_64 {
                self.write(MachineRegister::X86Rsp);
            }
        }
    }
    fn finish(self) -> calling_conventions::StateEffectsEvidence {
        calling_conventions::StateEffectsEvidence::new(
            calling_conventions::RegisterSet::new(self.reads),
            calling_conventions::RegisterSet::new(self.writes),
            self.used,
            self.clobbered,
        )
    }
}

impl AdapterInstructions {
    pub fn effects(&self) -> calling_conventions::StateEffectsEvidence {
        if self.operations.is_empty() {
            return calling_conventions::StateEffectsEvidence::empty();
        }
        let mut effects = Effects::with_capacity(self.operations.len());
        for operation in &self.operations {
            operation.record_effects(self.architecture, &mut effects);
        }
        effects.finish()
    }
}

// AArch64 can encode a naturally aligned, twelve-bit scaled displacement directly.
// Other byte offsets require an address register before the load or store.
fn needs_address_register(architecture: Architecture, offset: u32, size: u8) -> bool {
    architecture == Architecture::Aarch64
        && (!offset.is_multiple_of(u32::from(size)) || offset > 4095 * u32::from(size))
}

impl AdapterOperation {
    pub fn effects(&self, architecture: Architecture) -> calling_conventions::StateEffectsEvidence {
        let mut effects = Effects::with_capacity(1);
        self.record_effects(architecture, &mut effects);
        effects.finish()
    }

    fn record_effects(&self, architecture: Architecture, effects: &mut Effects) {
        use AdapterOperation as Op;
        use MachineRegister as R;
        use calling_conventions::MachineState as State;
        match *self {
            Op::Frame { bytes, .. } if bytes != 0 => {
                effects.stack(architecture, true);
                if architecture == Architecture::X86_64 {
                    effects.clobber(State::Flags);
                }
            }
            Op::Frame { .. } => {}
            Op::FrameMemory {
                register,
                offset,
                size,
                load,
                scratch,
            } => {
                effects.stack(architecture, false);
                if needs_address_register(architecture, offset, size) {
                    effects.write(scratch);
                    effects.read(scratch);
                }
                if load {
                    effects.write(register);
                } else {
                    effects.read(register);
                }
            }
            Op::PointerMemory {
                register,
                base,
                offset,
                size,
                load,
            } => {
                effects.read(base);
                if needs_address_register(architecture, offset, size) {
                    effects.write(base);
                }
                if load {
                    effects.write(register);
                } else {
                    effects.read(register);
                }
            }
            Op::FrameAddress { register, offset } => {
                effects.stack(architecture, false);
                effects.write(register);
                // AArch64 `ADD` immediate encodes only a 12-bit value (optionally shifted by 12);
                // any offset outside a single `ADD` emits a follow-up that reads `register` back.
                if architecture == Architecture::Aarch64
                    && ((offset >> 12) > 4095 || (offset >= 4096 && offset & 4095 != 0))
                {
                    effects.read(register);
                }
            }
            Op::AlignedFrameAddress { register, .. } => {
                effects.stack(architecture, false);
                effects.write(register);
                effects.read(register);
                if architecture == Architecture::X86_64 {
                    effects.clobber(State::Flags);
                }
            }
            Op::Constant { register, value } => {
                effects.write(register);
                if architecture == Architecture::Aarch64 {
                    // Canonical AArch64 materialization uses a single MOVZ or MOVN
                    // whenever at most one 16-bit chunk differs from all-0 or all-1;
                    // only multi-chunk materializations emit a follow-up MOVK that
                    // reads its destination register.
                    let chunks = [
                        value as u16,
                        (value >> 16) as u16,
                        (value >> 32) as u16,
                        (value >> 48) as u16,
                    ];
                    let nonzero = chunks.iter().filter(|&&chunk| chunk != 0).count();
                    let non_ones = chunks.iter().filter(|&&chunk| chunk != u16::MAX).count();
                    if nonzero.min(non_ones) > 1 {
                        effects.read(register);
                    }
                }
            }
            Op::SignExtend { register, .. } => {
                effects.read(register);
                effects.write(register);
            }
            Op::Call => {
                if architecture == Architecture::X86_64 {
                    effects.stack(architecture, true);
                } else {
                    effects.write(R::Aarch64X(30));
                }
                effects.clobber(State::InstructionPointer);
            }
            Op::Return => {
                if architecture == Architecture::X86_64 {
                    effects.stack(architecture, true);
                } else {
                    effects.read(R::Aarch64X(30));
                }
                effects.clobber(State::InstructionPointer);
            }
            Op::InterruptReturn => {
                for state in [
                    State::Flags,
                    State::InstructionPointer,
                    State::StackPointer,
                    State::SegmentState,
                ] {
                    effects.clobber(state);
                }
            }
            Op::ClearDirection => effects.clobber(State::Flags),
            Op::SaveFloatingControl {
                offset,
                scratch,
                address_scratch,
            } => {
                effects.stack(architecture, false);
                if architecture == Architecture::Aarch64 {
                    effects.write(scratch);
                    effects.read(scratch);
                    if needs_address_register(architecture, offset, 8) {
                        effects.write(address_scratch);
                        effects.read(address_scratch);
                    }
                }
            }
            Op::InstallCanonicalFloatingControl { scratch, .. } => {
                if architecture == Architecture::X86_64 {
                    effects.stack(architecture, false);
                } else if architecture == Architecture::Aarch64 {
                    effects.read(scratch);
                    effects.clobber(State::InstructionPointer);
                }
            }
            Op::RestoreFloatingControl {
                offset,
                scratch,
                address_scratch,
            } => {
                effects.stack(architecture, false);
                if architecture == Architecture::Aarch64 {
                    if needs_address_register(architecture, offset, 8) {
                        effects.write(address_scratch);
                        effects.read(address_scratch);
                    }
                    effects.write(scratch);
                    effects.read(scratch);
                    effects.clobber(State::InstructionPointer);
                }
            }
            Op::X86PushPop { register, pop } => {
                effects.stack(architecture, true);
                let Some(&register) = [
                    R::X86Rax,
                    R::X86Rcx,
                    R::X86Rdx,
                    R::X86Rbx,
                    R::X86Rsp,
                    R::X86Rbp,
                    R::X86Rsi,
                    R::X86Rdi,
                    R::X86R8,
                    R::X86R9,
                    R::X86R10,
                    R::X86R11,
                    R::X86R12,
                    R::X86R13,
                    R::X86R14,
                    R::X86R15,
                ]
                .get(usize::from(register)) else {
                    return;
                };
                if pop {
                    effects.write(register);
                } else {
                    effects.read(register);
                }
            }
            Op::X86AdjustStack { .. } => {
                effects.stack(architecture, true);
                effects.clobber(State::Flags);
            }
            Op::X86RequireEqual { register, .. } => {
                effects.read(register);
                effects.clobber(State::Flags);
                effects.clobber(State::InstructionPointer);
            }
            Op::X86IncrementChecked { register } => {
                effects.read(register);
                effects.write(register);
                effects.clobber(State::Flags);
                effects.clobber(State::InstructionPointer);
            }
            Op::X86DescriptorStore { .. } => {
                effects.stack(architecture, false);
                effects.use_state(State::ControlState);
            }
            Op::X86CompareEax { .. } => {
                effects.read(R::X86Rax);
                effects.clobber(State::Flags);
            }
            Op::X86Require(_) | Op::X86Stop => {
                effects.clobber(State::Flags);
                effects.clobber(State::InstructionPointer);
            }
            Op::X86Fixed(template) => template.effects(effects),
            Op::X86Scalar32(operation) => {
                use Scalar32Operation as S;
                match operation {
                    S::Move {
                        destination,
                        source,
                    } => {
                        effects.read(source);
                        effects.write(destination);
                    }
                    S::Or {
                        destination,
                        source,
                    } => {
                        effects.read(source);
                        effects.read(destination);
                        effects.write(destination);
                        effects.clobber(State::Flags);
                    }
                    S::And { register, .. } | S::ShiftLeft { register, .. } => {
                        effects.read(register);
                        effects.write(register);
                        effects.clobber(State::Flags);
                    }
                    S::Compare { register, .. } | S::Test { register, .. } => {
                        effects.read(register);
                        effects.clobber(State::Flags);
                    }
                    S::ByteSwap { register } => {
                        effects.read(register);
                        effects.write(register);
                    }
                }
            }
        }
    }
}

impl X86AdapterTemplate {
    fn effects(self, effects: &mut Effects) {
        use MachineRegister as R;
        use calling_conventions::MachineState as State;
        match self {
            Self::AlignStack => {
                effects.stack(Architecture::X86_64, true);
                effects.clobber(State::Flags);
            }
            Self::MaskAndTestIst => {
                effects.read(R::X86Rax);
                effects.write(R::X86Rax);
                effects.clobber(State::Flags);
            }
            Self::ShiftHighGateAddress | Self::HighDescriptorBase | Self::SelectorLimit => {
                effects.read(R::X86Rax);
                effects.write(R::X86Rax);
                effects.write(R::X86Rcx);
                effects.clobber(State::Flags);
            }
            Self::MergeMiddleGateAddress => {
                effects.read(R::X86Rax);
                effects.read(R::X86Rcx);
                effects.write(R::X86Rax);
                effects.write(R::X86Rcx);
                effects.clobber(State::Flags);
            }
            Self::MergeLowGateAddress => {
                effects.read(R::X86Rax);
                effects.read(R::X86Rcx);
                effects.write(R::X86Rax);
                effects.clobber(State::Flags);
            }
            Self::ReadTaskSelector => {
                effects.use_state(State::ControlState);
                effects.write(R::X86Rax);
                effects.read(R::X86Rax);
            }
            Self::TestSelectorAlignment | Self::TestSelectorNonzero | Self::CompareActiveRoot => {
                effects.read(R::X86Rax);
                effects.clobber(State::Flags);
            }
            Self::CompareDescriptorLimit => {
                effects.read(R::X86Rax);
                effects.read(R::X86Rdx);
                effects.clobber(State::Flags);
            }
            Self::AddDescriptorBase => {
                effects.read(R::X86Rcx);
                effects.read(R::X86Rdx);
                effects.write(R::X86Rdx);
                effects.clobber(State::Flags);
            }
            Self::MergeDescriptorBase => {
                effects.read(R::X86Rax);
                effects.read(R::X86Rcx);
                effects.write(R::X86Rcx);
                effects.clobber(State::Flags);
            }
            Self::FinishDescriptorBase => {
                effects.read(R::X86Rax);
                effects.read(R::X86Rcx);
                effects.write(R::X86Rax);
                effects.write(R::X86Rdx);
                effects.clobber(State::Flags);
            }
            Self::LoadIstTop => {
                effects.read(R::X86Rdx);
                effects.read(R::X86Rcx);
                effects.write(R::X86Rdx);
            }
            Self::LoadIstRoot => {
                effects.read(R::X86Rdx);
                effects.write(R::X86Rdx);
            }
            Self::CompareProvider => {
                effects.read(R::X86Rax);
                effects.read(R::X86Rcx);
                effects.clobber(State::Flags);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn single_pass_adapter_effects_match_folded_per_operation_compose() {
        let mut x86 = AdapterInstructions::new(Architecture::X86_64);
        x86.frame(32, 0, 0, true);
        x86.push(AdapterOperation::X86PushPop {
            register: 3,
            pop: false,
        });
        x86.push(AdapterOperation::X86Scalar32(Scalar32Operation::Or {
            destination: MachineRegister::X86Rax,
            source: MachineRegister::X86Rcx,
        }));
        x86.push(AdapterOperation::X86Fixed(
            X86AdapterTemplate::ReadTaskSelector,
        ));
        x86.push(AdapterOperation::Return);

        let expected = x86.operations.iter().fold(
            calling_conventions::StateEffectsEvidence::empty(),
            |acc, op| acc.compose(&op.effects(x86.architecture)),
        );
        assert_eq!(x86.effects(), expected);
        assert_eq!(
            AdapterInstructions::new(Architecture::Aarch64).effects(),
            calling_conventions::StateEffectsEvidence::empty()
        );
    }

    #[test]
    fn push_pop_effects_do_not_panic_on_out_of_range_register() {
        for pop in [false, true] {
            let effects =
                AdapterOperation::X86PushPop { register: 16, pop }.effects(Architecture::X86_64);
            assert_eq!(
                effects.registers_read().as_slice(),
                &[MachineRegister::X86Rsp]
            );
            assert_eq!(effects.registers().as_slice(), &[MachineRegister::X86Rsp]);
        }
    }
}
