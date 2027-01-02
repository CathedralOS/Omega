// We define compiler-owned source-assembly catalog metadata (`asm_catalog_entry`),
// modeled scratch-register views (`AsmRegisterView`), instruction contracts and
// refusal entries (`AsmInstructionContract`, `AsmInstructionRefusal`),
// architectural x86-64 trap-frame/control constants, and `X86FlagsEnvironment`.
// Source parsing is target-agnostic because target selection follows syntax
// construction, so this catalog makes accepted instruction shape, target
// applicability, authority requirements, operand constraints, machine-state
// effects, availability, and register clobbers explicit while recording
// recognized instructions without a complete source contract as refusal entries.
// The `instruction_kinds!` and `register_table!` macros keep each mnemonic,
// its `asm#` intrinsic name, and reverse lookups in one table.

// Scope boundary: this module owns only the closed instruction/register catalog
// and contract predicates. Assembly parsing, proof checking, and native code
// emission live in downstream compiler stages.

// Provenance: Psi/native register-event operation tags live in
// `register_operations/register_operations.rs`, scratch register slot tables
// live in `scratch_registers.rs`, and catalog unit tests live in `tests.rs`.

pub use register_operations::{AsmRegisterCarrier, AsmRegisterOperation};
pub use scratch_registers::{
    ASM_SCRATCH_CLOBBERS, ASM_SCRATCH_NAMES, ASM_SCRATCH_SLOT_COUNT, ASM_ZERO_FLAG_SLOT,
    is_unmodeled_aarch64_scratch_view, is_unmodeled_x86_scratch_view, scratch_register,
};

#[path = "register_operations/register_operations.rs"]
mod register_operations;

/// A complete general-purpose register view the source instruction catalog models.
/// Scratch temporaries, flags, and unmodeled aliases have no register view.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct AsmRegisterView(u8);

impl AsmRegisterView {
    const WIDE: u8 = 0x80;

    pub fn from_scratch_slot(slot: usize) -> Option<Self> {
        if slot < ASM_ZERO_FLAG_SLOT
            || (scratch_registers::ASM_ARM_REGISTER_START..ASM_SCRATCH_SLOT_COUNT).contains(&slot)
        {
            Some(Self(slot as u8))
        } else {
            None
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        let (slot, _, clobber) = scratch_register(name)?;
        Some(Self(
            slot as u8 | if name == clobber { Self::WIDE } else { 0 },
        ))
    }

    pub fn from_tag(tag: u8) -> Option<Self> {
        Self::from_scratch_slot(usize::from(Self(tag).slot()))?;
        Some(Self(tag))
    }

    pub const fn tag(self) -> u8 {
        self.0
    }

    /// Both widths define the whole parent. A narrow write zeroes its high half.
    pub const fn slot(self) -> u8 {
        self.0 & !Self::WIDE
    }

    pub const fn bits(self) -> u16 {
        if self.0 & Self::WIDE != 0 { 64 } else { 32 }
    }

    pub fn name(self) -> &'static str {
        if self.bits() == 64 {
            self.clobber()
        } else {
            ASM_SCRATCH_NAMES[usize::from(self.slot())]
        }
    }

    pub fn clobber(self) -> &'static str {
        let slot = usize::from(self.slot());
        if slot < ASM_ZERO_FLAG_SLOT {
            ASM_SCRATCH_CLOBBERS[slot]
        } else {
            scratch_registers::ASM_ARM_CLOBBERS[slot - scratch_registers::ASM_ARM_REGISTER_START]
        }
    }

    pub fn parent(self) -> crate::native_call::MachineRegister {
        use crate::native_call::MachineRegister::*;
        const X86_PARENTS: [crate::native_call::MachineRegister; ASM_ZERO_FLAG_SLOT] = [
            X86Rax, X86Rbx, X86Rcx, X86Rdx, X86Rsi, X86Rdi, X86R8, X86R9, X86R10, X86R11, X86R12,
            X86R13, X86R14, X86R15,
        ];
        if let Some(parent) = X86_PARENTS.get(usize::from(self.slot())) {
            *parent
        } else {
            Aarch64X(self.slot() - scratch_registers::ASM_ARM_REGISTER_START as u8)
        }
    }

    pub fn target(self) -> AsmTargetApplicability {
        if usize::from(self.slot()) < ASM_ZERO_FLAG_SLOT {
            AsmTargetApplicability::X86_64
        } else {
            AsmTargetApplicability::Aarch64
        }
    }

    /// Whether this scratch register view is the ordinary scalar integer
    /// result register for its architecture (`rax` on x86-64, `x0` on AArch64).
    pub const fn is_ordinary_scalar_result(self) -> bool {
        matches!(
            self.slot() as usize,
            0 | scratch_registers::ASM_ARM_REGISTER_START
        )
    }
}

mod scratch_registers;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmInstructionAvailability {
    UserChecked,
    DeriverOnly,
}

/// The operation determines both the wrapping word result and its flag equations.
/// Operand roles independently decide where the result goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordOperation {
    Add,
    AddWithCarry(CarryChain),
    Subtract,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
}

/// Chain instructions consume a single incoming bit. The two x86 chains
/// update just that bit. Arm ADCS updates the arithmetic flags together.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CarryChain {
    Carry,
    Overflow,
    Nzcv,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProductForm {
    /// Unsigned high half of two explicit 64-bit register inputs.
    High,
    /// High and low destinations, implicit data register and explicit source.
    Split,
    /// x86 one-operand product writes the data and accumulator pair.
    Accumulator { signed: bool },
    /// x86 two-operand IMUL keeps only the low word.
    InPlaceSigned,
}

// Positional roles determine the destination independently of the memory
// operation. ST aliases discard the old value, never the atomic read itself.
use crate::atomic::MemoryOrdering;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AtomicUpdate {
    Exchange,
    CompareExchange,
    Add,
    Clear,
    Toggle,
    Set,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AtomicResult {
    ReplaceInput,
    ReplaceAccumulator,
    ReplaceExpected,
    Separate,
    Discard,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AtomicForm {
    pub update: AtomicUpdate,
    pub result: AtomicResult,
    pub ordering: MemoryOrdering,
}

impl AtomicForm {
    /// Failure observes the cell but never publishes the replacement.
    pub const fn failure_ordering(self) -> MemoryOrdering {
        use MemoryOrdering::*;
        match self.ordering {
            GlobalOrder => GlobalOrder,
            Receive | ReceivePublish => Receive,
            NoOrdering | Publish => NoOrdering,
        }
    }

    fn decode(mnemonic: &str) -> Option<Self> {
        use AtomicResult::*;
        use AtomicUpdate::*;
        use MemoryOrdering::*;
        if mnemonic == "lock.cmpxchg" {
            return Some(Self {
                update: CompareExchange,
                result: ReplaceAccumulator,
                ordering: GlobalOrder,
            });
        }
        if matches!(mnemonic, "xchg" | "lock.xadd") {
            return Some(Self {
                update: if mnemonic == "xchg" { Exchange } else { Add },
                result: ReplaceInput,
                ordering: GlobalOrder,
            });
        }
        let (stem, result) = if let Some(stem) = mnemonic.strip_prefix("ld") {
            (stem, Separate)
        } else if let Some(stem) = mnemonic.strip_prefix("st") {
            (stem, Discard)
        } else if mnemonic.starts_with("cas") {
            (mnemonic, ReplaceExpected)
        } else if mnemonic.starts_with("swp") {
            (mnemonic, Separate)
        } else {
            return None;
        };
        let (update, suffix) = match stem.as_bytes().get(..3)? {
            b"cas" if stem == mnemonic => (CompareExchange, &stem[3..]),
            b"swp" if stem == mnemonic => (Exchange, &stem[3..]),
            b"add" => (Add, &stem[3..]),
            b"clr" => (Clear, &stem[3..]),
            b"eor" => (Toggle, &stem[3..]),
            b"set" => (Set, &stem[3..]),
            _ => return None,
        };
        let ordering = match suffix {
            "" => NoOrdering,
            "l" => Publish,
            "a" if result != Discard => Receive,
            "al" if result != Discard => ReceivePublish,
            _ => return None,
        };
        Some(Self {
            update,
            result,
            ordering,
        })
    }
}

/// Logical status bits use their x86 image positions for snapshot packing.
/// Arm uses only C, Z, N and V. C denotes no borrow after subtraction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FlagEffects {
    pub reads: u16,
    pub defines: u16,
    pub undefined: u16,
}

impl FlagEffects {
    pub const CARRY: u16 = 1;
    pub const PARITY: u16 = 1 << 2;
    pub const SIGN: u16 = 1 << 7;
    pub const ZERO: u16 = 1 << 6;
    pub const OVERFLOW: u16 = 1 << 11;
    pub const NZCV: u16 = Self::CARRY | Self::ZERO | Self::OVERFLOW | (1 << 7);
    pub const STATUS: u16 = Self::NZCV | (1 << 2) | (1 << 4);

    pub const fn preserves(self, flag: u16) -> bool {
        (self.defines | self.undefined) & flag == 0
    }
}

/// Each test consumes just its named bits. Branch direction is separate
/// so complementary instructions share the same predicate computation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FlagTest {
    Zero,
    Carry,
    Overflow,
    Sign,
    Parity,
    SignedLess,
    SignedLessEqual,
    BelowOrEqual,
    LowerOrSame,
}

impl FlagTest {
    pub fn arm_condition(suffix: &str) -> Option<(Self, bool)> {
        Some(match suffix {
            "eq" => (Self::Zero, true),
            "ne" => (Self::Zero, false),
            "cs" | "hs" => (Self::Carry, true),
            "cc" | "lo" => (Self::Carry, false),
            "vs" => (Self::Overflow, true),
            "vc" => (Self::Overflow, false),
            "mi" => (Self::Sign, true),
            "pl" => (Self::Sign, false),
            "lt" => (Self::SignedLess, true),
            "ge" => (Self::SignedLess, false),
            "le" => (Self::SignedLessEqual, true),
            "gt" => (Self::SignedLessEqual, false),
            "ls" => (Self::LowerOrSame, true),
            "hi" => (Self::LowerOrSame, false),
            _ => return None,
        })
    }

    fn x86_condition(suffix: &str) -> Option<(Self, bool)> {
        Some(match suffix {
            "z" | "e" => (Self::Zero, true),
            "nz" | "ne" => (Self::Zero, false),
            "b" | "c" | "nae" => (Self::Carry, true),
            "ae" | "nb" | "nc" => (Self::Carry, false),
            "o" => (Self::Overflow, true),
            "no" => (Self::Overflow, false),
            "s" => (Self::Sign, true),
            "ns" => (Self::Sign, false),
            "p" | "pe" => (Self::Parity, true),
            "np" | "po" => (Self::Parity, false),
            "l" | "nge" => (Self::SignedLess, true),
            "ge" | "nl" => (Self::SignedLess, false),
            "le" | "ng" => (Self::SignedLessEqual, true),
            "g" | "nle" => (Self::SignedLessEqual, false),
            "be" | "na" => (Self::BelowOrEqual, true),
            "a" | "nbe" => (Self::BelowOrEqual, false),
            _ => return None,
        })
    }

    pub const fn inputs(self) -> u16 {
        use FlagEffects as Flag;
        match self {
            Self::Zero => Flag::ZERO,
            Self::Carry => Flag::CARRY,
            Self::Overflow => Flag::OVERFLOW,
            Self::Sign => Flag::SIGN,
            Self::Parity => Flag::PARITY,
            Self::SignedLess => Flag::SIGN | Flag::OVERFLOW,
            Self::SignedLessEqual => Flag::SIGN | Flag::OVERFLOW | Flag::ZERO,
            Self::BelowOrEqual | Self::LowerOrSame => Flag::CARRY | Flag::ZERO,
        }
    }
}

impl WordOperation {
    pub const fn flags(self, architecture: AsmTargetApplicability) -> FlagEffects {
        use CarryChain::{Carry, Nzcv, Overflow};
        let all = if matches!(architecture, AsmTargetApplicability::Aarch64) {
            FlagEffects::NZCV
        } else {
            FlagEffects::STATUS
        };
        let (reads, defines, undefined) = match self {
            Self::Add | Self::Subtract => (0, all, 0),
            Self::BitwiseAnd | Self::BitwiseOr | Self::BitwiseXor => (0, all & !16, 16),
            Self::AddWithCarry(Carry) => (FlagEffects::CARRY, FlagEffects::CARRY, 0),
            Self::AddWithCarry(Overflow) => (FlagEffects::OVERFLOW, FlagEffects::OVERFLOW, 0),
            Self::AddWithCarry(Nzcv) => (FlagEffects::CARRY, FlagEffects::NZCV, 0),
        };
        FlagEffects {
            reads,
            defines,
            undefined,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordOperands {
    InPlace,
    SeparateDestination,
    FlagsOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArithmeticForm {
    pub operation: WordOperation,
    pub operands: WordOperands,
}

impl ArithmeticForm {
    /// Resolve the destination (if written) and both sources before any write.
    pub fn bind<Operand: Copy>(
        self,
        operands: &[Operand],
    ) -> Option<(Option<Operand>, Operand, Operand)> {
        match (self.operands, operands) {
            (WordOperands::InPlace, &[left, right]) => Some((Some(left), left, right)),
            (WordOperands::SeparateDestination, &[destination, left, right]) => {
                Some((Some(destination), left, right))
            }
            (WordOperands::FlagsOnly, &[left, right]) => Some((None, left, right)),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordTransform {
    SwapBytes,
    Invert,
    LeadingZeros,
    TrailingZeros,
    CountOnes,
    ReverseBits,
    Multiply,
    SignedDivide,
    UnsignedDivide,
    ShiftLeft,
    ShiftRight,
    SignedShiftRight,
    RotateRight,
    RotateLeft,
}

/// Operand layout is independent of how the resulting word is computed.
/// Arm shift aliases accept a count below the view width. X86 immediate
/// shifts take an encoded byte and mask it at the point of computation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TransformInputs {
    InPlace,
    Unary,
    Pair,
    Shift,
    ImmediateByte,
    InPlaceShift,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmInstructionShape {
    Transform(WordTransform, TransformInputs),
    CheckedReturn,
    JumpState,
    Arithmetic(ArithmeticForm),
    Product(ProductForm),
    Divide { signed: bool },
    Atomic(AtomicForm),
    ConditionalJump { test: FlagTest, when_set: bool },
    ConditionalMove { test: FlagTest, when_set: bool },
    ConditionalSelect { test: FlagTest, when_set: bool },
    ConditionalSet { test: FlagTest, when_set: bool },
    Halt,
    SwapGsBase,
    SoftwareInterrupt,
    PortOut,
    PortIn,
    PortOut16,
    PortIn16,
    PortOut32,
    PortIn32,
    RegisterMove, // Data move between writable Omega place and readable value.
    MemoryTransfer(AsmMemoryTransferKind, IndexMode),
    EffectiveAddress,
    MemoryFence(AsmFenceKind),
    InterruptControl(AsmInterruptControlKind),
    FlagsSnapshot,
    FlagsRestore,
    MsrRead,
    MsrWrite,
    TimeStampCounterRead,
    ControlRegisterRead(AsmControlRegister),
    ControlRegisterWrite(AsmControlRegister),
    SystemRegisterRead(AsmSystemRegister),
    SystemRegisterWrite(AsmSystemRegister),
    InstructionSerialization(AsmInstructionSerializationKind),
    TimingState(AsmTimingStateKind),
    SchedulingHint(AsmSchedulingHintKind),
    CacheOperation(AsmCacheOperationKind),
    DescriptorTableLoad,
    GlobalDescriptorTable(AsmGlobalDescriptorTableOperation),
    FxState(AsmFxStateOperation),
    PrivilegeExit(AsmPrivilegeExitKind),
    // An x86-64 packed-integer instruction over typed array places. Its operand
    // contract is the matching declaration in core `assembly_packed_integer.omg`.
    PackedInteger(crate::sealed_intrinsics::PackedIntegerPrimitive),
    DerivedExit,
}

// Each instruction kind below names one source mnemonic, and its intrinsic is
// that mnemonic under the `asm#` prefix unless a row spells a distinct suffix
// (the AArch64 `dmb` options). One table per kind keeps the mnemonic, the
// intrinsic name, and the reverse lookup from drifting apart.
macro_rules! instruction_kinds {
    ($kind:ident { $($variant:ident => $mnemonic:literal $(as $suffix:literal)?,)+ }) => {
        impl $kind {
            pub const ALL: [Self; [$(stringify!($variant)),+].len()] = [$(Self::$variant),+];

            pub const fn mnemonic(self) -> &'static str {
                match self {
                    $(Self::$variant => $mnemonic,)+
                }
            }

            pub const fn intrinsic_name(self) -> &'static str {
                match self {
                    $(Self::$variant => intrinsic_name!($($suffix)? $mnemonic),)+
                }
            }

            pub fn from_intrinsic_name(name: &str) -> Option<Self> {
                #[allow(unreachable_patterns)]
                match name {
                    $(intrinsic_name!($($suffix)? $mnemonic) => Some(Self::$variant),)+
                    _ => None,
                }
            }
        }
    };
}

macro_rules! intrinsic_name {
    ($suffix:literal $mnemonic:literal) => {
        concat!("asm#", $suffix)
    };
    ($mnemonic:literal) => {
        concat!("asm#", $mnemonic)
    };
}

macro_rules! some_or_none {
    () => {
        None
    };
    ($value:expr) => {
        Some($value)
    };
}

// A register row names the register, its read mnemonic, and (when source may
// write it) its write mnemonic. Intrinsics prefix those mnemonics with `asm#`,
// and the catalog operands carry the register name as the target register. A
// `via` variant forwards every query to the wrapped register family.
macro_rules! register_table {
    ($register:ident $(via $family:ident ($family_ty:ty))? {
        $($variant:ident: $name:literal, $read:literal $(, $write:literal)?;)+
    }) => {
        impl $register {
            pub const fn name(self) -> &'static str {
                match self {
                    $(Self::$family(register) => register.name(),)?
                    $(Self::$variant => $name,)+
                }
            }

            pub const fn read_mnemonic(self) -> &'static str {
                match self {
                    $(Self::$family(register) => register.read_mnemonic(),)?
                    $(Self::$variant => $read,)+
                }
            }

            pub const fn write_mnemonic(self) -> Option<&'static str> {
                match self {
                    $(Self::$family(register) => register.write_mnemonic(),)?
                    $(Self::$variant => some_or_none!($($write)?),)+
                }
            }

            pub const fn read_intrinsic_name(self) -> &'static str {
                match self {
                    $(Self::$family(register) => register.read_intrinsic_name(),)?
                    $(Self::$variant => concat!("asm#", $read),)+
                }
            }

            pub const fn write_intrinsic_name(self) -> Option<&'static str> {
                match self {
                    $(Self::$family(register) => register.write_intrinsic_name(),)?
                    $(Self::$variant => some_or_none!($(concat!("asm#", $write))?),)+
                }
            }

            const fn read_operands(self) -> &'static [AsmOperandConstraint] {
                match self {
                    $(Self::$family(register) => register.read_operands(),)?
                    $(Self::$variant => const { &[register_destination_operand($name)] },)+
                }
            }

            const fn write_operands(self) -> &'static [AsmOperandConstraint] {
                match self {
                    $(Self::$family(register) => register.write_operands(),)?
                    $(Self::$variant => const { &[register_value_operand($name)] },)+
                }
            }

            pub fn from_read_mnemonic(name: &str) -> Option<Self> {
                match name {
                    $($read => Some(Self::$variant),)+
                    _ => {
                        $(if let Some(register) = <$family_ty>::from_read_mnemonic(name) {
                            return Some(Self::$family(register));
                        })?
                        None
                    }
                }
            }

            pub fn from_write_mnemonic(name: &str) -> Option<Self> {
                match name {
                    $($($write => Some(Self::$variant),)?)+
                    _ => {
                        $(if let Some(register) = <$family_ty>::from_write_mnemonic(name) {
                            return Some(Self::$family(register));
                        })?
                        None
                    }
                }
            }

            pub fn from_read_intrinsic_name(name: &str) -> Option<Self> {
                match name {
                    $(concat!("asm#", $read) => Some(Self::$variant),)+
                    _ => {
                        $(if let Some(register) = <$family_ty>::from_read_intrinsic_name(name) {
                            return Some(Self::$family(register));
                        })?
                        None
                    }
                }
            }

            pub fn from_write_intrinsic_name(name: &str) -> Option<Self> {
                match name {
                    $($(concat!("asm#", $write) => Some(Self::$variant),)?)+
                    _ => {
                        $(if let Some(register) = <$family_ty>::from_write_intrinsic_name(name) {
                            return Some(Self::$family(register));
                        })?
                        None
                    }
                }
            }
        }
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AsmGlobalDescriptorTableOperation {
    Store,
    Load,
}

instruction_kinds! {
    AsmGlobalDescriptorTableOperation {
        Store => "sgdt",
        Load => "lgdt",
    }
}

impl AsmGlobalDescriptorTableOperation {
    /// SGDT writes its memory operand; LGDT reads it. Keep this direction
    /// with the action so admission and operand effects agree.
    pub const fn writes_operand(self) -> bool {
        matches!(self, Self::Store)
    }
}

/// Unprivileged 64-bit x86-64 FPU/SSE/MXCSR state save/restore (`fxsave64`/`fxrstor64`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AsmFxStateOperation {
    Save,
    Restore,
}

instruction_kinds! {
    AsmFxStateOperation {
        Save => "fxsave64",
        Restore => "fxrstor64",
    }
}

impl AsmFxStateOperation {
    /// `fxsave64` writes the 512-byte buffer; `fxrstor64` reads it.
    pub const fn writes_operand(self) -> bool {
        matches!(self, Self::Save)
    }
}

/// Privileged x86-64 non-local trap/privilege-transition block exit (`iretq`, `sysret`/`sysretq`).
///
/// The `*FullContext` variants atomically restore the 15 general-purpose
/// registers (ordered `[rax, rbx, rcx, rdx, rsi, rdi, rbp, r8, r9, r10, r11,
/// r12, r13, r14, r15]`) from a borrowed `[u64; 15]` register block (and user
/// `rsp` for `SystemReturnFullContext`) right before the architectural exit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AsmPrivilegeExitKind {
    InterruptReturn,
    SystemReturn,
    InterruptReturnFullContext,
    SystemReturnFullContext,
}

instruction_kinds! {
    AsmPrivilegeExitKind {
        InterruptReturn => "iretq",
        SystemReturn => "sysretq",
        InterruptReturnFullContext => "iretq",
        SystemReturnFullContext => "sysretq",
    }
}

impl AsmPrivilegeExitKind {
    pub const fn input_count(self) -> usize {
        match self {
            Self::InterruptReturn | Self::InterruptReturnFullContext => 5,
            Self::SystemReturn => 2,
            Self::SystemReturnFullContext => 3,
        }
    }

    pub const fn restores_register_block(self) -> bool {
        matches!(
            self,
            Self::InterruptReturnFullContext | Self::SystemReturnFullContext
        )
    }

    pub const fn is_interrupt_return(self) -> bool {
        matches!(
            self,
            Self::InterruptReturn | Self::InterruptReturnFullContext
        )
    }

    pub const fn is_system_return(self) -> bool {
        matches!(self, Self::SystemReturn | Self::SystemReturnFullContext)
    }
}

/// Modeled x86-64 hardware arrival frame for an exact-control hardware-entry
/// `asm machine` (`wiki/spec/language/assembly.md#privilege-and-trap-frame-instructions`).
///
/// An exact-control hardware entry is entered directly by x86-64 hardware
/// (an IDT gate or `SYSCALL` via `IA32_LSTAR`), emits zero uncontracted
/// prologue, callee-save spills, or epilogue, and exits only through a
/// modeled non-returning privilege exit (`iretq`/`sysretq`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AssemblyHardwareEntry {
    /// 5-qword IDT arrival frame (`[RIP, CS, RFLAGS, RSP, SS]`, 40 bytes) at `[RSP]`.
    IdtNoErrorCode,
    /// 6-qword IDT arrival frame (`[ERROR_CODE, RIP, CS, RFLAGS, RSP, SS]`, 48 bytes) at `[RSP]`.
    IdtErrorCode,
    /// `SYSCALL` arrival (`RCX = user RIP`, `R11 = user RFLAGS`, `RSP = user RSP`,
    /// entered with user `GS.base` active).
    Syscall,
}

impl AssemblyHardwareEntry {
    pub const fn wire_tag(self) -> u8 {
        match self {
            Self::IdtNoErrorCode => 1,
            Self::IdtErrorCode => 2,
            Self::Syscall => 3,
        }
    }

    pub const fn from_wire_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::IdtNoErrorCode),
            2 => Some(Self::IdtErrorCode),
            3 => Some(Self::Syscall),
            _ => None,
        }
    }

    pub const fn idt_frame_words(self) -> Option<u64> {
        match self {
            Self::IdtNoErrorCode => Some(5),
            Self::IdtErrorCode => Some(6),
            Self::Syscall => None,
        }
    }

    pub const fn hardware_frame_bytes(self) -> u32 {
        match self {
            Self::IdtNoErrorCode => 40,
            Self::IdtErrorCode => 48,
            Self::Syscall => 0,
        }
    }

    pub const fn enters_with_user_gs(self) -> bool {
        matches!(self, Self::Syscall)
    }
}

/// Architectural x86-64 checked-assembly contract constants for privilege,
/// trap-frame, and FPU/SSE instructions (`wiki/spec/language/assembly.md`).
pub const X86_CR3_PAGE_ALIGNMENT_MASK: u64 = 0xfff;
pub const X86_CR3_MAX_PHYSICAL_ADDRESS: u64 = 0x000f_ffff_ffff_f000;
pub const X86_CANONICAL_LOW_MAX: u64 = 0x0000_7fff_ffff_ffff;
pub const X86_CANONICAL_HIGH_MIN: u64 = 0xffff_8000_0000_0000;
/// Safe `RFLAGS` bits permitted across `iretq`/`sysretq`:
/// CF(0), fixed-1(1), PF(2), AF(4), ZF(6), SF(7), IF(9), DF(10), OF(11),
/// RF(16), AC(18), ID(21). Forbids TF, IOPL, NT, VM, VIF, VIP, and reserved bits.
pub const X86_SAFE_TRAP_RFLAGS_MASK: u64 = 0x0025_0ed7;
pub const X86_MSR_IA32_STAR: u32 = 0xc000_0081;
pub const X86_MSR_IA32_LSTAR: u32 = 0xc000_0082;
pub const X86_FXSAVE_ALIGNMENT: u64 = 16;
pub const X86_CANONICAL_X87_FCW: u16 = 0x037f;
pub const X86_CANONICAL_MXCSR: u32 = 0x0000_1f80;
pub const X86_MXCSR_CONTROL_MASK: u32 = 0xffff_ffc0;

#[cfg(test)]
pub const fn is_valid_x86_cr3_root(value: u64) -> bool {
    (value & X86_CR3_PAGE_ALIGNMENT_MASK) == 0 && value <= X86_CR3_MAX_PHYSICAL_ADDRESS
}

pub const fn is_canonical_x86_address(value: u64) -> bool {
    value <= X86_CANONICAL_LOW_MAX || value >= X86_CANONICAL_HIGH_MIN
}

#[cfg(test)]
pub const fn is_canonical_x86_user_address(value: u64) -> bool {
    value <= X86_CANONICAL_LOW_MAX
}

#[cfg(test)]
pub const fn is_safe_x86_trap_rflags(rflags: u64) -> bool {
    (rflags & 2) == 2 && (rflags & !X86_SAFE_TRAP_RFLAGS_MASK) == 0
}

#[cfg(test)]
pub const fn is_valid_x86_iret_selectors(cs: u64, ss: u64) -> bool {
    if cs > 0xffff || ss > 0xffff {
        return false;
    }
    // Both selectors must target the GDT (TI bit 2 == 0) and CS must be non-null.
    if (cs & 4) != 0 || (ss & 4) != 0 || (cs & 0xfff8) == 0 {
        return false;
    }
    let cs_rpl = cs & 3;
    let ss_rpl = ss & 3;
    // Ring-0 return (SS may be null or a Ring-0 GDT selector) or Ring-3 return (non-null Ring-3 SS).
    (cs_rpl == 0 && ss_rpl == 0) || (cs_rpl == 3 && ss_rpl == 3 && (ss & 0xfff8) != 0)
}

#[cfg(test)]
pub const fn is_valid_x86_star_msr(star: u64) -> bool {
    let kernel_cs = (star >> 32) & 0xffff;
    let sysret_base = (star >> 48) & 0xffff;
    // Kernel CS: non-null Ring-0 GDT selector.
    // SYSRET base: GDT selector base that does not wrap 16 bits at +16.
    (kernel_cs & 7) == 0
        && (kernel_cs & 0xfff8) != 0
        && (sysret_base & 4) == 0
        && sysret_base <= 0xffef
}

#[cfg(test)]
pub const fn is_valid_x86_lstar_msr(lstar: u64) -> bool {
    lstar != 0 && is_canonical_x86_address(lstar)
}

#[cfg(test)]
pub const fn is_canonical_fxsave_control_state(bytes: &[u8; 512]) -> bool {
    let fcw = u16::from_le_bytes([bytes[0], bytes[1]]);
    let mxcsr = u32::from_le_bytes([bytes[24], bytes[25], bytes[26], bytes[27]]);
    fcw == X86_CANONICAL_X87_FCW && (mxcsr & X86_MXCSR_CONTROL_MASK) == X86_CANONICAL_MXCSR
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NarrowAccess {
    ZeroExtend,
    SignExtend,
    StoreLow,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmMemoryTransferKind {
    Load,  // `ldr destination, place`
    Store, // `str value, place`
    LoadPair,
    StorePair,
    Narrow { access: NarrowAccess, bits: u16 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IndexMode {
    Direct,
    Pre,
    Post,
}

impl AsmMemoryTransferKind {
    pub fn paired(self) -> bool {
        matches!(self, Self::LoadPair | Self::StorePair)
    }

    // Source indices count elements. Instruction displacements count bytes.
    // Pair offsets have seven signed scaled bits, singles nine signed bytes.
    pub fn element_delta(self, register_bits: u16, bytes: i64) -> Option<i64> {
        let bits = match self {
            Self::Narrow { bits, .. } => bits,
            Self::Load | Self::Store | Self::LoadPair | Self::StorePair => register_bits,
        };
        let scale = i64::from(bits / 8);
        if !matches!(bits, 8 | 16 | 32 | 64) || bytes % scale != 0 {
            return None;
        }
        let elements = bytes / scale;
        let fits = if self.paired() {
            (-64..64).contains(&elements)
        } else {
            (-256..256).contains(&bytes)
        };
        fits.then_some(elements)
    }
}

fn arm_transfer(mnemonic: &str) -> Option<(AsmMemoryTransferKind, IndexMode)> {
    use AsmMemoryTransferKind::{Load, LoadPair, Narrow, Store, StorePair};
    use NarrowAccess::{SignExtend, StoreLow, ZeroExtend};
    let (base, mode) = match mnemonic.rsplit_once('.') {
        Some((base, "pre")) => (base, IndexMode::Pre),
        Some((base, "post")) => (base, IndexMode::Post),
        Some(_) => return None,
        None => (mnemonic, IndexMode::Direct),
    };
    if mode != IndexMode::Direct && (base.starts_with("ldur") || base.starts_with("stur")) {
        return None;
    }
    let kind = match base {
        "ldr" | "ldur" => Load,
        "str" | "stur" => Store,
        "ldp" => LoadPair,
        "stp" => StorePair,
        "ldrb" | "ldurb" => Narrow {
            access: ZeroExtend,
            bits: 8,
        },
        "ldrh" | "ldurh" => Narrow {
            access: ZeroExtend,
            bits: 16,
        },
        "ldrsb" | "ldursb" => Narrow {
            access: SignExtend,
            bits: 8,
        },
        "ldrsh" | "ldursh" => Narrow {
            access: SignExtend,
            bits: 16,
        },
        "ldrsw" | "ldursw" => Narrow {
            access: SignExtend,
            bits: 32,
        },
        "strb" | "sturb" => Narrow {
            access: StoreLow,
            bits: 8,
        },
        "strh" | "sturh" => Narrow {
            access: StoreLow,
            bits: 16,
        },
        _ => return None,
    };
    Some((kind, mode))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmTimingStateKind {
    /// AArch64 `mrs Xt, DIT` (`FEAT_DIT`).
    ReadDit,
    /// AArch64 `msr DIT, #1` / `msr DIT, Xt` / rejected `msr DIT, #0` (`FEAT_DIT`).
    WriteDit,
    /// AArch64 `sb` (`FEAT_SB`).
    SpeculationBarrier,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmInstructionSerializationKind {
    Serialize,                         // x86_64 `serialize`
    InstructionSynchronizationBarrier, // AArch64 `isb`
}

instruction_kinds! {
    AsmInstructionSerializationKind {
        Serialize => "serialize",
        InstructionSynchronizationBarrier => "isb",
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmCacheOperationKind {
    WriteBackInvalidate,   // x86_64 `wbinvd`
    Invalidate,            // x86_64 `invd`
    WriteBackNoInvalidate, // x86_64 `wbnoinvd`
}

instruction_kinds! {
    AsmCacheOperationKind {
        WriteBackInvalidate => "wbinvd",
        Invalidate => "invd",
        WriteBackNoInvalidate => "wbnoinvd",
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmSchedulingHintKind {
    SpinPause,        // x86_64 `pause`
    Yield,            // AArch64 `yield`
    Nop,              // `nop` on both supported ISAs
    WaitForEvent,     // AArch64 `wfe`
    WaitForInterrupt, // AArch64 `wfi`
    SendEvent,        // AArch64 `sev`
    SendEventLocal,   // AArch64 `sevl`
}

instruction_kinds! {
    AsmSchedulingHintKind {
        SpinPause => "pause",
        Yield => "yield",
        Nop => "nop",
        WaitForEvent => "wfe",
        WaitForInterrupt => "wfi",
        SendEvent => "sev",
        SendEventLocal => "sevl",
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AsmControlRegister {
    Cr0,
    Cr2,
    Cr3,
    Cr4,
}

register_table! {
    AsmControlRegister {
        Cr0: "cr0", "read_cr0", "write_cr0";
        Cr2: "cr2", "read_cr2";
        Cr3: "cr3", "read_cr3", "write_cr3";
        Cr4: "cr4", "read_cr4", "write_cr4";
    }
}

#[cfg(test)]
impl AsmControlRegister {
    pub(crate) const ALL: [Self; 4] = [Self::Cr0, Self::Cr2, Self::Cr3, Self::Cr4];
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AsmSystemRegister {
    Control(AsmControlRegister),
    Rflags,
    SctlrEl1,
    TcrEl1,
    Ttbr0El1,
    Ttbr1El1,
    MairEl1,
    VbarEl1,
    TpidrEl1,
    EsrEl1,
    FarEl1,
}

register_table! {
    AsmSystemRegister via Control(AsmControlRegister) {
        Rflags: "rflags", "pushfq", "popfq";
        SctlrEl1: "sctlr_el1", "read_sctlr_el1", "write_sctlr_el1";
        TcrEl1: "tcr_el1", "read_tcr_el1", "write_tcr_el1";
        Ttbr0El1: "ttbr0_el1", "read_ttbr0_el1", "write_ttbr0_el1";
        Ttbr1El1: "ttbr1_el1", "read_ttbr1_el1", "write_ttbr1_el1";
        MairEl1: "mair_el1", "read_mair_el1", "write_mair_el1";
        VbarEl1: "vbar_el1", "read_vbar_el1", "write_vbar_el1";
        TpidrEl1: "tpidr_el1", "read_tpidr_el1", "write_tpidr_el1";
        EsrEl1: "esr_el1", "read_esr_el1";
        FarEl1: "far_el1", "read_far_el1";
    }
}

impl AsmSystemRegister {
    pub const fn target_applicability(self) -> AsmTargetApplicability {
        match self {
            Self::Rflags | Self::Control(_) => AsmTargetApplicability::X86_64,
            Self::SctlrEl1
            | Self::TcrEl1
            | Self::Ttbr0El1
            | Self::Ttbr1El1
            | Self::MairEl1
            | Self::VbarEl1
            | Self::TpidrEl1
            | Self::EsrEl1
            | Self::FarEl1 => AsmTargetApplicability::Aarch64,
        }
    }

    pub const fn catalog_id(self) -> u8 {
        match self {
            Self::Control(AsmControlRegister::Cr0) => 10,
            Self::Control(AsmControlRegister::Cr2) => 11,
            Self::Control(AsmControlRegister::Cr3) => 12,
            Self::Control(AsmControlRegister::Cr4) => 13,
            Self::SctlrEl1 => 0,
            Self::TcrEl1 => 1,
            Self::Ttbr0El1 => 2,
            Self::Ttbr1El1 => 3,
            Self::MairEl1 => 4,
            Self::VbarEl1 => 5,
            Self::TpidrEl1 => 6,
            Self::EsrEl1 => 7,
            Self::FarEl1 => 8,
            Self::Rflags => 9,
        }
    }

    pub const fn from_catalog_id(identity: u8) -> Option<Self> {
        Some(match identity {
            0 => Self::SctlrEl1,
            1 => Self::TcrEl1,
            2 => Self::Ttbr0El1,
            3 => Self::Ttbr1El1,
            4 => Self::MairEl1,
            5 => Self::VbarEl1,
            6 => Self::TpidrEl1,
            7 => Self::EsrEl1,
            8 => Self::FarEl1,
            9 => Self::Rflags,
            10 => Self::Control(AsmControlRegister::Cr0),
            11 => Self::Control(AsmControlRegister::Cr2),
            12 => Self::Control(AsmControlRegister::Cr3),
            13 => Self::Control(AsmControlRegister::Cr4),
            _ => return None,
        })
    }

    #[cfg(test)]
    pub(crate) const ALL: [Self; 14] = [
        Self::Control(AsmControlRegister::Cr0),
        Self::Control(AsmControlRegister::Cr2),
        Self::Control(AsmControlRegister::Cr3),
        Self::Control(AsmControlRegister::Cr4),
        Self::Rflags,
        Self::SctlrEl1,
        Self::TcrEl1,
        Self::Ttbr0El1,
        Self::Ttbr1El1,
        Self::MairEl1,
        Self::VbarEl1,
        Self::TpidrEl1,
        Self::EsrEl1,
        Self::FarEl1,
    ];
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum AsmTargetApplicability {
    #[default]
    Any,
    X86_64,
    Aarch64,
}

impl AsmTargetApplicability {
    pub fn intersect(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Any, target) | (target, Self::Any) => Some(target),
            (left, right) if left == right => Some(left),
            _ => None,
        }
    }

    pub const fn architecture_name(self) -> &'static str {
        match self {
            Self::Any => "any",
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
        }
    }

    pub fn accepts_target_name(self, target: &str) -> bool {
        use crate::native_call::{Architecture, target_platform};
        let architecture = target_platform(target).map(|(architecture, _)| architecture);
        match self {
            Self::Any => true,
            Self::X86_64 => architecture == Some(Architecture::X86_64),
            Self::Aarch64 => architecture == Some(Architecture::Aarch64),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmAuthorityRequirement {
    None,
    MachineOwner,
    MachineAndInterruptControl,
    PortIo,
    IdtControl,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AsmFenceKind {
    Load,
    Store,
    Full,
    Aarch64Load,
    Aarch64Store,
    Aarch64Full,
}

instruction_kinds! {
    AsmFenceKind {
        Load => "lfence",
        Store => "sfence",
        Full => "mfence",
        Aarch64Load => "dmb" as "dmb_ld",
        Aarch64Store => "dmb" as "dmb_st",
        Aarch64Full => "dmb" as "dmb_sy",
    }
}

impl AsmFenceKind {
    pub const fn target(self) -> AsmTargetApplicability {
        match self {
            Self::Load | Self::Store | Self::Full => AsmTargetApplicability::X86_64,
            Self::Aarch64Load | Self::Aarch64Store | Self::Aarch64Full => {
                AsmTargetApplicability::Aarch64
            }
        }
    }

    pub fn from_aarch64_option(option: &str) -> Option<Self> {
        match option {
            "ld" => Some(Self::Aarch64Load),
            "st" => Some(Self::Aarch64Store),
            "sy" => Some(Self::Aarch64Full),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmMemoryOrdering {
    None,
    Fence(AsmFenceKind),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AsmInterruptControlKind {
    Disable,
    Enable,
}

instruction_kinds! {
    AsmInterruptControlKind {
        Disable => "cli",
        Enable => "sti",
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmInterruptFlagEffect {
    None,
    Disable,
    EnableAfterNextInstruction,
    RestoreFromOperand,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmFlagsDataFlow {
    None,
    ArithmeticResult,
    ConditionalBranch,
    SnapshotToOperand,
    RestoreFromOperand,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmOperandAccess {
    Read,
    ReadPlace,
    Write,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AsmOperandConstraint {
    pub role: &'static str, // Source-facing role used in diagnostics (`port`, `value`, ...).
    pub target_register: &'static str, // Exact architectural register the realized sequence presents.
    pub access: AsmOperandAccess,
    pub expected_type_name: &'static str,
    pub maximum_literal: Option<u64>, // Literals are admitted only when this bound is present.
}

impl AsmOperandConstraint {
    pub const fn read(
        role: &'static str,
        target_register: &'static str,
        expected_type_name: &'static str,
        maximum_literal: u64,
    ) -> Self {
        Self {
            role,
            target_register,
            access: AsmOperandAccess::Read,
            expected_type_name,
            maximum_literal: Some(maximum_literal),
        }
    }

    pub const fn write_place(
        role: &'static str,
        target_register: &'static str,
        expected_type_name: &'static str,
    ) -> Self {
        Self {
            role,
            target_register,
            access: AsmOperandAccess::Write,
            expected_type_name,
            maximum_literal: None,
        }
    }

    pub const fn read_place(
        role: &'static str,
        target_register: &'static str,
        expected_type_name: &'static str,
    ) -> Self {
        Self {
            role,
            target_register,
            access: AsmOperandAccess::ReadPlace,
            expected_type_name,
            maximum_literal: None,
        }
    }

    pub const fn expected_type_name(self) -> &'static str {
        self.expected_type_name
    }

    pub const fn maximum_literal(self) -> Option<u64> {
        self.maximum_literal
    }

    #[cfg(test)]
    pub const fn requires_place(self) -> bool {
        matches!(
            self.access,
            AsmOperandAccess::ReadPlace | AsmOperandAccess::Write
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AsmInstructionContract {
    pub availability: AsmInstructionAvailability,
    pub shape: AsmInstructionShape,
    pub target: AsmTargetApplicability,
    pub required_authority: AsmAuthorityRequirement,
    pub operands: &'static [AsmOperandConstraint], // Fixed source-order target-register constraints.
    pub memory_ordering: AsmMemoryOrdering,        // Ordering established by the instruction.
    pub interrupt_flag_effect: AsmInterruptFlagEffect, // Architectural interrupt-flag transition.
    pub flags_data_flow: AsmFlagsDataFlow,         // Explicit RFLAGS value flow.
    pub clobbers: &'static [&'static str], // Registers changed by the realized instruction sequence.
}

impl AsmInstructionContract {
    pub fn word_feature(self) -> Option<crate::cpu_features::CpuFeature> {
        use crate::cpu_features::{Aarch64TargetFeature, CpuFeature, X86TargetFeature};
        if let AsmInstructionShape::TimingState(kind) = self.shape {
            return Some(match kind {
                AsmTimingStateKind::ReadDit | AsmTimingStateKind::WriteDit => {
                    CpuFeature::Aarch64(Aarch64TargetFeature::Dit)
                }
                AsmTimingStateKind::SpeculationBarrier => {
                    CpuFeature::Aarch64(Aarch64TargetFeature::Sb)
                }
            });
        }
        if matches!(self.shape, AsmInstructionShape::Atomic(_))
            && self.target == AsmTargetApplicability::Aarch64
        {
            return Some(CpuFeature::Aarch64(Aarch64TargetFeature::Lse));
        }
        if let AsmInstructionShape::Arithmetic(form) = self.shape {
            return match form.operation {
                WordOperation::AddWithCarry(CarryChain::Carry | CarryChain::Overflow) => {
                    Some(CpuFeature::X86_64(X86TargetFeature::Adx))
                }
                WordOperation::AddWithCarry(CarryChain::Nzcv)
                | WordOperation::Add
                | WordOperation::BitwiseAnd
                | WordOperation::BitwiseOr
                | WordOperation::BitwiseXor
                | WordOperation::Subtract => None,
            };
        }
        if self.target == AsmTargetApplicability::X86_64
            && let AsmInstructionShape::Transform(operation, inputs) = self.shape
        {
            let feature = match (operation, inputs) {
                (WordTransform::LeadingZeros, TransformInputs::Unary) => X86TargetFeature::Lzcnt,
                (WordTransform::TrailingZeros, TransformInputs::Unary) => X86TargetFeature::Bmi1,
                (WordTransform::CountOnes, TransformInputs::Unary) => X86TargetFeature::Popcnt,
                (
                    WordTransform::ShiftLeft
                    | WordTransform::ShiftRight
                    | WordTransform::SignedShiftRight
                    | WordTransform::RotateRight,
                    TransformInputs::Pair | TransformInputs::ImmediateByte,
                ) => X86TargetFeature::Bmi2,
                _ => return None,
            };
            return Some(CpuFeature::X86_64(feature));
        }
        if let AsmInstructionShape::Product(form) = self.shape {
            return match form {
                ProductForm::Split => Some(CpuFeature::X86_64(X86TargetFeature::Bmi2)),
                ProductForm::High
                | ProductForm::Accumulator { .. }
                | ProductForm::InPlaceSigned => None,
            };
        }
        None
    }

    fn without_side_effects(shape: AsmInstructionShape, target: AsmTargetApplicability) -> Self {
        Self {
            availability: AsmInstructionAvailability::UserChecked,
            shape,
            target,
            required_authority: AsmAuthorityRequirement::None,
            operands: NO_OPERANDS,
            memory_ordering: AsmMemoryOrdering::None,
            interrupt_flag_effect: AsmInterruptFlagEffect::None,
            flags_data_flow: AsmFlagsDataFlow::None,
            clobbers: NO_CLOBBERS,
        }
    }

    fn machine_authority(
        shape: AsmInstructionShape,
        target: AsmTargetApplicability,
        operands: &'static [AsmOperandConstraint],
        clobbers: &'static [&'static str],
    ) -> Self {
        Self {
            availability: AsmInstructionAvailability::UserChecked,
            shape,
            target,
            required_authority: AsmAuthorityRequirement::MachineOwner,
            operands,
            memory_ordering: AsmMemoryOrdering::None,
            interrupt_flag_effect: AsmInterruptFlagEffect::None,
            flags_data_flow: AsmFlagsDataFlow::None,
            clobbers,
        }
    }

    pub fn memory_fence(kind: AsmFenceKind) -> Self {
        Self {
            availability: AsmInstructionAvailability::UserChecked,
            shape: AsmInstructionShape::MemoryFence(kind),
            target: kind.target(),
            required_authority: AsmAuthorityRequirement::None,
            operands: NO_OPERANDS,
            memory_ordering: AsmMemoryOrdering::Fence(kind),
            interrupt_flag_effect: AsmInterruptFlagEffect::None,
            flags_data_flow: AsmFlagsDataFlow::None,
            clobbers: NO_CLOBBERS,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmInstructionRefusal {
    HiddenControlExit, // A return, call, or indirect branch would bypass Omega state edges.
    UnmodeledMemoryAccess, // No provenance/permission-bearing operand contract exists yet.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmCatalogEntry {
    Contract(AsmInstructionContract),
    Refused(AsmInstructionRefusal),
}

const NO_OPERANDS: &[AsmOperandConstraint] = &[];
const PORT_OUT_OPERANDS: &[AsmOperandConstraint] = &[
    AsmOperandConstraint::read("port", "dx", "u16", u16::MAX as u64),
    AsmOperandConstraint::read("value", "al", "u8", u8::MAX as u64),
];
const PORT_OUT16_OPERANDS: &[AsmOperandConstraint] = &[
    AsmOperandConstraint::read("port", "dx", "u16", u16::MAX as u64),
    AsmOperandConstraint::read("value", "ax", "u16", u16::MAX as u64),
];
const PORT_OUT32_OPERANDS: &[AsmOperandConstraint] = &[
    AsmOperandConstraint::read("port", "dx", "u16", u16::MAX as u64),
    AsmOperandConstraint::read("value", "eax", "u32", u32::MAX as u64),
];
const SOFTWARE_INTERRUPT_OPERANDS: &[AsmOperandConstraint] = &[AsmOperandConstraint::read(
    "vector",
    "imm8",
    "u8",
    u8::MAX as u64,
)];
const PORT_IN_OPERANDS: &[AsmOperandConstraint] = &[
    AsmOperandConstraint::write_place("destination", "al", "u8"),
    AsmOperandConstraint::read("port", "dx", "u16", u16::MAX as u64),
];
const PORT_IN16_OPERANDS: &[AsmOperandConstraint] = &[
    AsmOperandConstraint::write_place("destination", "ax", "u16"),
    AsmOperandConstraint::read("port", "dx", "u16", u16::MAX as u64),
];
const PORT_IN32_OPERANDS: &[AsmOperandConstraint] = &[
    AsmOperandConstraint::write_place("destination", "eax", "u32"),
    AsmOperandConstraint::read("port", "dx", "u16", u16::MAX as u64),
];
const FLAGS_SNAPSHOT_OPERANDS: &[AsmOperandConstraint] = &[AsmOperandConstraint::write_place(
    "destination",
    "rflags",
    "u64",
)];
const FLAGS_RESTORE_OPERANDS: &[AsmOperandConstraint] = &[AsmOperandConstraint::read_place(
    "saved flags",
    "rflags",
    "u64",
)];
const MSR_READ_OPERANDS: &[AsmOperandConstraint] = &[
    AsmOperandConstraint::write_place("destination", "edx:eax", "u64"),
    AsmOperandConstraint::read("MSR index", "ecx", "u32", u32::MAX as u64),
];
const MSR_WRITE_OPERANDS: &[AsmOperandConstraint] = &[
    AsmOperandConstraint::read("MSR index", "ecx", "u32", u32::MAX as u64),
    AsmOperandConstraint::read("value", "edx:eax", "u64", u64::MAX),
];
const RDTSC_OPERANDS: &[AsmOperandConstraint] = &[AsmOperandConstraint::write_place(
    "destination",
    "edx:eax",
    "u64",
)];

const fn register_destination_operand(target_register: &'static str) -> AsmOperandConstraint {
    AsmOperandConstraint::write_place("destination", target_register, "u64")
}

const fn register_value_operand(target_register: &'static str) -> AsmOperandConstraint {
    AsmOperandConstraint::read("value", target_register, "u64", u64::MAX)
}

const NO_CLOBBERS: &[&str] = &[];
const PORT_OUT_CLOBBERS: &[&str] = &["rax", "rdx", "r10", "r11", "r15"];
const PORT_IN_CLOBBERS: &[&str] = &["rax", "rdx", "r10", "r15"];
const FLAGS_OPERAND_CLOBBERS: &[&str] = &["r10", "r15"];
const MSR_READ_CLOBBERS: &[&str] = &["rax", "rcx", "rdx", "r10", "r11", "r15"];
const MSR_WRITE_CLOBBERS: &[&str] = &["rax", "rcx", "rdx", "r10", "r11", "r15"];
const RDTSC_CLOBBERS: &[&str] = &["rax", "rdx"];
const CONTROL_REGISTER_READ_CLOBBERS: &[&str] = &["r10", "r15"];
const CONTROL_REGISTER_WRITE_CLOBBERS: &[&str] = &["rax", "r10", "r11", "r15"];
const SYSTEM_REGISTER_READ_CLOBBERS: &[&str] = &["x9", "x15"];
const SYSTEM_REGISTER_WRITE_CLOBBERS: &[&str] = &["x9", "x10", "x11", "x15"];
const GDTR_STORE_OPERANDS: &[AsmOperandConstraint] = &[AsmOperandConstraint::read_place(
    "destination",
    "r10",
    "@write [u8; 10]",
)];
const GDTR_LOAD_OPERANDS: &[AsmOperandConstraint] = &[AsmOperandConstraint::read_place(
    "descriptor",
    "r10",
    "@[u8; 10]",
)];
const IDT_DESCRIPTOR_OPERANDS: &[AsmOperandConstraint] = &[AsmOperandConstraint::read_place(
    "IDT descriptor",
    "r10",
    "IdtDescriptor",
)];
const IDT_DESCRIPTOR_CLOBBERS: &[&str] = &["r10"];
const FXSAVE_OPERANDS: &[AsmOperandConstraint] = &[AsmOperandConstraint::read_place(
    "destination",
    "r10",
    "@mutable [u8; 512]",
)];
const FXRSTOR_OPERANDS: &[AsmOperandConstraint] = &[AsmOperandConstraint::read_place(
    "source",
    "r10",
    "@[u8; 512]",
)];
const FXSTATE_CLOBBERS: &[&str] = &["r10"];
const IRETQ_OPERANDS: &[AsmOperandConstraint] = &[
    AsmOperandConstraint::read("rip", "rip", "u64", u64::MAX),
    AsmOperandConstraint::read("cs", "cs", "u64", u64::MAX),
    AsmOperandConstraint::read("rflags", "rflags", "u64", u64::MAX),
    AsmOperandConstraint::read("rsp", "rsp", "u64", u64::MAX),
    AsmOperandConstraint::read("ss", "ss", "u64", u64::MAX),
];
const SYSRET_OPERANDS: &[AsmOperandConstraint] = &[
    AsmOperandConstraint::read("rip", "rcx", "u64", u64::MAX),
    AsmOperandConstraint::read("rflags", "r11", "u64", u64::MAX),
];
const SYSRET_CLOBBERS: &[&str] = &["rcx", "r10", "r11"];

// The packed-integer instruction contracts live in core
// `assembly_packed_integer.omg`. A file whose `asm` regions spell one of those
// instructions imports it under this alias; the `#` keeps source code from
// naming the alias or writing the import itself.
pub const PACKED_INTEGER_CONTRACTS_ALIAS: &str = "asm#packed_integer";
pub const PACKED_INTEGER_CONTRACTS_ROOT: &str = "omega";
pub const PACKED_INTEGER_CONTRACTS_COMPONENTS: [&str; 4] =
    ["language", "core", "hardware", "assembly_packed_integer"];

pub fn asm_intrinsic_mnemonic(intrinsic_name: &str) -> Option<&'static str> {
    if let Some(register) = AsmControlRegister::from_read_intrinsic_name(intrinsic_name) {
        return Some(register.read_mnemonic());
    }
    if let Some(register) = AsmControlRegister::from_write_intrinsic_name(intrinsic_name) {
        return register.write_mnemonic();
    }
    if let Some(register) = AsmSystemRegister::from_read_intrinsic_name(intrinsic_name) {
        return Some(register.read_mnemonic());
    }
    if let Some(register) = AsmSystemRegister::from_write_intrinsic_name(intrinsic_name) {
        return register.write_mnemonic();
    }
    if let Some(kind) = AsmFenceKind::from_intrinsic_name(intrinsic_name) {
        return Some(kind.mnemonic());
    }
    if let Some(kind) = AsmInterruptControlKind::from_intrinsic_name(intrinsic_name) {
        return Some(kind.mnemonic());
    }
    if let Some(kind) = AsmInstructionSerializationKind::from_intrinsic_name(intrinsic_name) {
        return Some(kind.mnemonic());
    }
    if let Some(kind) = AsmSchedulingHintKind::from_intrinsic_name(intrinsic_name) {
        return Some(kind.mnemonic());
    }
    if let Some(kind) = AsmCacheOperationKind::from_intrinsic_name(intrinsic_name) {
        return Some(kind.mnemonic());
    }
    match intrinsic_name {
        "asm#hlt" => Some("hlt"),
        "asm#swapgs" => Some("swapgs"),
        "asm#int" => Some("int"),
        "asm#sgdt" => Some("sgdt"),
        "asm#lgdt" => Some("lgdt"),
        "asm#fxsave64" => Some("fxsave64"),
        "asm#fxrstor64" => Some("fxrstor64"),
        "asm#iretq" => Some("iretq"),
        "asm#sysretq" => Some("sysretq"),
        "asm#port_out" => Some("out"),
        "asm#port_in" => Some("in"),
        "asm#port_out16" => Some("outw"),
        "asm#port_in16" => Some("inw"),
        "asm#port_out32" => Some("outl"),
        "asm#port_in32" => Some("inl"),
        "asm#pushfq" => Some("pushfq"),
        "asm#popfq" => Some("popfq"),
        "asm#rdmsr" => Some("rdmsr"),
        "asm#wrmsr" => Some("wrmsr"),
        "asm#rdtsc" => Some("rdtsc"),
        _ => None,
    }
}

pub fn asm_catalog_entry(mnemonic: &str) -> Option<AsmCatalogEntry> {
    resolve_asm_form(mnemonic, None, None)
}

/// Overloaded spellings use arity to distinguish destructive x86 forms
/// from Arm's independent destination. Register checks still enforce the ISA.
pub fn resolve_asm_form(
    mnemonic: &str,
    arity: Option<usize>,
    condition: Option<&str>,
) -> Option<AsmCatalogEntry> {
    use AsmAuthorityRequirement::{
        IdtControl as IdtControlAuthority, MachineAndInterruptControl, MachineOwner,
        None as NoAuthority, PortIo as PortIoAuthority,
    };
    use AsmCatalogEntry::{Contract, Refused};
    use AsmFenceKind::{Full, Load, Store};
    use AsmFlagsDataFlow::{
        None as NoFlagsDataFlow, RestoreFromOperand as RestoreFlags,
        SnapshotToOperand as SnapshotFlags,
    };
    use AsmInstructionAvailability::{DeriverOnly, UserChecked};
    use AsmInstructionRefusal::{HiddenControlExit, UnmodeledMemoryAccess};
    use AsmInstructionSerializationKind::{InstructionSynchronizationBarrier, Serialize};
    use AsmInstructionShape::{
        CacheOperation, DerivedExit, DescriptorTableLoad, FlagsRestore, FlagsSnapshot, Halt,
        InstructionSerialization, InterruptControl, JumpState, MemoryTransfer, MsrRead, MsrWrite,
        PortIn, PortIn16, PortIn32, PortOut, PortOut16, PortOut32, RegisterMove, SchedulingHint,
        SoftwareInterrupt, SwapGsBase, TimeStampCounterRead,
    };
    use AsmInterruptControlKind::{Disable, Enable};
    use AsmInterruptFlagEffect::{
        Disable as DisablesInterrupts, EnableAfterNextInstruction, None as NoInterruptChange,
        RestoreFromOperand as RestoreInterruptFlag,
    };
    use AsmMemoryOrdering::None as NoOrdering;
    use AsmSchedulingHintKind::{
        Nop, SendEvent, SendEventLocal, SpinPause, WaitForEvent, WaitForInterrupt, Yield,
    };
    use AsmTargetApplicability::{Aarch64, Any, X86_64};

    if let Some(register) = AsmControlRegister::from_read_mnemonic(mnemonic) {
        return Some(Contract(AsmInstructionContract::machine_authority(
            AsmInstructionShape::ControlRegisterRead(register),
            X86_64,
            register.read_operands(),
            CONTROL_REGISTER_READ_CLOBBERS,
        )));
    }
    if let Some(register) = AsmControlRegister::from_write_mnemonic(mnemonic) {
        return Some(Contract(AsmInstructionContract::machine_authority(
            AsmInstructionShape::ControlRegisterWrite(register),
            X86_64,
            register.write_operands(),
            CONTROL_REGISTER_WRITE_CLOBBERS,
        )));
    }
    if let Some(register) = AsmSystemRegister::from_read_mnemonic(mnemonic) {
        if register == AsmSystemRegister::Rflags {
            return Some(Contract(AsmInstructionContract {
                availability: UserChecked,
                shape: FlagsSnapshot,
                target: X86_64,
                required_authority: NoAuthority,
                operands: FLAGS_SNAPSHOT_OPERANDS,
                memory_ordering: NoOrdering,
                interrupt_flag_effect: NoInterruptChange,
                flags_data_flow: SnapshotFlags,
                clobbers: FLAGS_OPERAND_CLOBBERS,
            }));
        }
        if let AsmSystemRegister::Control(_) = register {
            return None;
        }
        return Some(Contract(AsmInstructionContract::machine_authority(
            AsmInstructionShape::SystemRegisterRead(register),
            Aarch64,
            register.read_operands(),
            SYSTEM_REGISTER_READ_CLOBBERS,
        )));
    }
    // The popfq row below owns the rflags restore contract.
    if let Some(register) = AsmSystemRegister::from_write_mnemonic(mnemonic)
        && register != AsmSystemRegister::Rflags
    {
        if let AsmSystemRegister::Control(_) = register {
            return None;
        }
        return Some(Contract(AsmInstructionContract::machine_authority(
            AsmInstructionShape::SystemRegisterWrite(register),
            Aarch64,
            register.write_operands(),
            SYSTEM_REGISTER_WRITE_CLOBBERS,
        )));
    }

    if let Some(primitive) =
        crate::sealed_intrinsics::PackedIntegerPrimitive::from_mnemonic(mnemonic)
    {
        return Some(Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::PackedInteger(primitive),
            primitive.assembly_form().0,
        )));
    }

    if let Some((kind, mode)) = arm_transfer(mnemonic) {
        return Some(Contract(AsmInstructionContract::without_side_effects(
            MemoryTransfer(kind, mode),
            Aarch64,
        )));
    }
    use WordOperands::{FlagsOnly, InPlace, SeparateDestination};
    use WordOperation::{Add, BitwiseAnd, Subtract};
    let arithmetic = |target, operation, operands, clobbers| {
        Contract(AsmInstructionContract {
            flags_data_flow: AsmFlagsDataFlow::ArithmeticResult,
            clobbers,
            ..AsmInstructionContract::without_side_effects(
                AsmInstructionShape::Arithmetic(ArithmeticForm {
                    operation,
                    operands,
                }),
                target,
            )
        })
    };
    let preserving = |operation| {
        Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::Arithmetic(ArithmeticForm {
                operation,
                operands: SeparateDestination,
            }),
            Aarch64,
        ))
    };
    let branch = |target, test, when_set| {
        Contract(AsmInstructionContract {
            flags_data_flow: AsmFlagsDataFlow::ConditionalBranch,
            ..AsmInstructionContract::without_side_effects(
                AsmInstructionShape::ConditionalJump { test, when_set },
                target,
            )
        })
    };
    if let Some((test, when_set)) = mnemonic.strip_prefix('j').and_then(FlagTest::x86_condition) {
        return Some(branch(X86_64, test, when_set));
    }
    if let Some((test, when_set)) = mnemonic
        .strip_prefix("b.")
        .and_then(FlagTest::arm_condition)
    {
        return Some(branch(Aarch64, test, when_set));
    }
    if let Some((test, when_set)) = mnemonic
        .strip_prefix("cmov")
        .and_then(FlagTest::x86_condition)
    {
        return Some(Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::ConditionalMove { test, when_set },
            X86_64,
        )));
    }
    if let Some((test, when_set)) = mnemonic
        .strip_prefix("set")
        .and_then(FlagTest::x86_condition)
    {
        return Some(Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::ConditionalSet { test, when_set },
            X86_64,
        )));
    }
    let transform = |target, operation, inputs| {
        Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::Transform(operation, inputs),
            target,
        ))
    };
    let status_result = |shape| {
        let mut form = AsmInstructionContract::without_side_effects(shape, X86_64);
        form.flags_data_flow = AsmFlagsDataFlow::ArithmeticResult;
        form.clobbers = &["rflags"];
        Contract(form)
    };
    if let Some(form) = AtomicForm::decode(mnemonic) {
        let shape = AsmInstructionShape::Atomic(form);
        let target = if matches!(
            form.result,
            AtomicResult::ReplaceInput | AtomicResult::ReplaceAccumulator
        ) {
            if matches!(
                form.update,
                AtomicUpdate::Add | AtomicUpdate::CompareExchange
            ) {
                return Some(status_result(shape));
            }
            X86_64
        } else {
            Aarch64
        };
        return Some(Contract(AsmInstructionContract::without_side_effects(
            shape, target,
        )));
    }
    let status_transform =
        |operation, inputs| status_result(AsmInstructionShape::Transform(operation, inputs));
    let entry = match mnemonic {
        "mul" if arity == Some(1) => {
            status_result(AsmInstructionShape::Product(ProductForm::Accumulator {
                signed: false,
            }))
        }
        "imul" if arity == Some(2) => {
            status_result(AsmInstructionShape::Product(ProductForm::InPlaceSigned))
        }
        "imul" => status_result(AsmInstructionShape::Product(ProductForm::Accumulator {
            signed: true,
        })),
        "div" => status_result(AsmInstructionShape::Divide { signed: false }),
        "idiv" => status_result(AsmInstructionShape::Divide { signed: true }),
        "shl" | "sal" => status_transform(WordTransform::ShiftLeft, TransformInputs::InPlaceShift),
        "shr" => status_transform(WordTransform::ShiftRight, TransformInputs::InPlaceShift),
        "sar" => status_transform(
            WordTransform::SignedShiftRight,
            TransformInputs::InPlaceShift,
        ),
        "rol" => status_transform(WordTransform::RotateLeft, TransformInputs::InPlaceShift),
        "ror" if arity == Some(2) => {
            status_transform(WordTransform::RotateRight, TransformInputs::InPlaceShift)
        }
        "lzcnt" => status_transform(WordTransform::LeadingZeros, TransformInputs::Unary),
        "tzcnt" => status_transform(WordTransform::TrailingZeros, TransformInputs::Unary),
        "popcnt" => status_transform(WordTransform::CountOnes, TransformInputs::Unary),
        "shlx" => transform(X86_64, WordTransform::ShiftLeft, TransformInputs::Pair),
        "shrx" => transform(X86_64, WordTransform::ShiftRight, TransformInputs::Pair),
        "sarx" => transform(
            X86_64,
            WordTransform::SignedShiftRight,
            TransformInputs::Pair,
        ),
        "rorx" => transform(
            X86_64,
            WordTransform::RotateRight,
            TransformInputs::ImmediateByte,
        ),
        "bswap" => transform(X86_64, WordTransform::SwapBytes, TransformInputs::InPlace),
        "not" => transform(X86_64, WordTransform::Invert, TransformInputs::InPlace),
        "rev" => transform(Aarch64, WordTransform::SwapBytes, TransformInputs::Unary),
        "mvn" => transform(Aarch64, WordTransform::Invert, TransformInputs::Unary),
        "clz" => transform(Aarch64, WordTransform::LeadingZeros, TransformInputs::Unary),
        "rbit" => transform(Aarch64, WordTransform::ReverseBits, TransformInputs::Unary),
        "mul" => transform(Aarch64, WordTransform::Multiply, TransformInputs::Pair),
        "udiv" => transform(
            Aarch64,
            WordTransform::UnsignedDivide,
            TransformInputs::Pair,
        ),
        "sdiv" => transform(Aarch64, WordTransform::SignedDivide, TransformInputs::Pair),
        "lslv" => transform(Aarch64, WordTransform::ShiftLeft, TransformInputs::Pair),
        "lsrv" => transform(Aarch64, WordTransform::ShiftRight, TransformInputs::Pair),
        "asrv" => transform(
            Aarch64,
            WordTransform::SignedShiftRight,
            TransformInputs::Pair,
        ),
        "rorv" => transform(Aarch64, WordTransform::RotateRight, TransformInputs::Pair),
        "lsl" => transform(Aarch64, WordTransform::ShiftLeft, TransformInputs::Shift),
        "lsr" => transform(Aarch64, WordTransform::ShiftRight, TransformInputs::Shift),
        "asr" => transform(
            Aarch64,
            WordTransform::SignedShiftRight,
            TransformInputs::Shift,
        ),
        "ror" => transform(Aarch64, WordTransform::RotateRight, TransformInputs::Shift),
        "and" if arity == Some(3) => preserving(BitwiseAnd),
        "add" if arity == Some(3) => preserving(Add),
        "sub" if arity == Some(3) => preserving(Subtract),
        "orr" => preserving(WordOperation::BitwiseOr),
        "eor" => preserving(WordOperation::BitwiseXor),
        "and" => arithmetic(X86_64, BitwiseAnd, InPlace, &["rflags"]),
        "or" => arithmetic(X86_64, WordOperation::BitwiseOr, InPlace, &["rflags"]),
        "xor" => arithmetic(X86_64, WordOperation::BitwiseXor, InPlace, &["rflags"]),
        "mulx" => Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::Product(ProductForm::Split),
            X86_64,
        )),
        "umulh" => Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::Product(ProductForm::High),
            Aarch64,
        )),
        "adcx" => arithmetic(
            X86_64,
            WordOperation::AddWithCarry(CarryChain::Carry),
            InPlace,
            &["cf"],
        ),
        "adox" => arithmetic(
            X86_64,
            WordOperation::AddWithCarry(CarryChain::Overflow),
            InPlace,
            &["of"],
        ),
        "adcs" => arithmetic(
            Aarch64,
            WordOperation::AddWithCarry(CarryChain::Nzcv),
            SeparateDestination,
            &["nzcv"],
        ),
        "add" => arithmetic(X86_64, Add, InPlace, &["rflags"]),
        "sub" => arithmetic(X86_64, Subtract, InPlace, &["rflags"]),
        "test" => arithmetic(X86_64, BitwiseAnd, FlagsOnly, &["rflags"]),
        "adds" => arithmetic(Aarch64, Add, SeparateDestination, &["nzcv"]),
        "subs" => arithmetic(Aarch64, Subtract, SeparateDestination, &["nzcv"]),
        "cmp" => arithmetic(Any, Subtract, FlagsOnly, NO_CLOBBERS),
        "b" => Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::JumpState,
            Aarch64,
        )),
        "csel" | "cset" => {
            let (test, when_set) = FlagTest::arm_condition(condition?)?;
            let shape = if mnemonic == "cset" {
                AsmInstructionShape::ConditionalSet { test, when_set }
            } else {
                AsmInstructionShape::ConditionalSelect { test, when_set }
            };
            Contract(AsmInstructionContract::without_side_effects(shape, Aarch64))
        }
        "jmp" => Contract(AsmInstructionContract::without_side_effects(JumpState, Any)),
        "hlt" => Contract(AsmInstructionContract::machine_authority(
            Halt,
            Any,
            NO_OPERANDS,
            NO_CLOBBERS,
        )),
        "swapgs" => Contract(AsmInstructionContract::machine_authority(
            SwapGsBase,
            X86_64,
            NO_OPERANDS,
            NO_CLOBBERS,
        )),
        "int" => Contract(AsmInstructionContract {
            required_authority: MachineAndInterruptControl,
            ..AsmInstructionContract::machine_authority(
                SoftwareInterrupt,
                X86_64,
                SOFTWARE_INTERRUPT_OPERANDS,
                NO_CLOBBERS,
            )
        }),
        "out" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: PortOut,
            target: X86_64,
            required_authority: PortIoAuthority,
            operands: PORT_OUT_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: PORT_OUT_CLOBBERS,
        }),
        "in" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: PortIn,
            target: X86_64,
            required_authority: PortIoAuthority,
            operands: PORT_IN_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: PORT_IN_CLOBBERS,
        }),
        "outw" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: PortOut16,
            target: X86_64,
            required_authority: PortIoAuthority,
            operands: PORT_OUT16_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: PORT_OUT_CLOBBERS,
        }),
        "inw" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: PortIn16,
            target: X86_64,
            required_authority: PortIoAuthority,
            operands: PORT_IN16_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: PORT_IN_CLOBBERS,
        }),
        "outl" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: PortOut32,
            target: X86_64,
            required_authority: PortIoAuthority,
            operands: PORT_OUT32_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: PORT_OUT_CLOBBERS,
        }),
        "inl" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: PortIn32,
            target: X86_64,
            required_authority: PortIoAuthority,
            operands: PORT_IN32_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: PORT_IN_CLOBBERS,
        }),
        "rdtsc" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: TimeStampCounterRead,
            target: X86_64,
            required_authority: NoAuthority,
            operands: RDTSC_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: RDTSC_CLOBBERS,
        }),
        "lfence" => Contract(AsmInstructionContract::memory_fence(Load)),
        "sfence" => Contract(AsmInstructionContract::memory_fence(Store)),
        "mfence" => Contract(AsmInstructionContract::memory_fence(Full)),
        "dmb" => Contract(AsmInstructionContract::memory_fence(
            AsmFenceKind::Aarch64Full,
        )),
        "cli" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: InterruptControl(Disable),
            target: X86_64,
            required_authority: MachineOwner,
            operands: NO_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: DisablesInterrupts,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: NO_CLOBBERS,
        }),
        "sti" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: InterruptControl(Enable),
            target: X86_64,
            required_authority: MachineOwner,
            operands: NO_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: EnableAfterNextInstruction,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: NO_CLOBBERS,
        }),
        "popfq" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: FlagsRestore,
            target: X86_64,
            required_authority: MachineOwner,
            operands: FLAGS_RESTORE_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: RestoreInterruptFlag,
            flags_data_flow: RestoreFlags,
            clobbers: FLAGS_OPERAND_CLOBBERS,
        }),
        "rdmsr" => Contract(AsmInstructionContract::machine_authority(
            MsrRead,
            X86_64,
            MSR_READ_OPERANDS,
            MSR_READ_CLOBBERS,
        )),
        "wrmsr" => Contract(AsmInstructionContract::machine_authority(
            MsrWrite,
            X86_64,
            MSR_WRITE_OPERANDS,
            MSR_WRITE_CLOBBERS,
        )),
        "serialize" => Contract(AsmInstructionContract::without_side_effects(
            InstructionSerialization(Serialize),
            X86_64,
        )),
        "isb" => Contract(AsmInstructionContract::without_side_effects(
            InstructionSerialization(InstructionSynchronizationBarrier),
            Aarch64,
        )),
        "mrs" => Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::TimingState(AsmTimingStateKind::ReadDit),
            Aarch64,
        )),
        "msr" => Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::TimingState(AsmTimingStateKind::WriteDit),
            Aarch64,
        )),
        "sb" => Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::TimingState(AsmTimingStateKind::SpeculationBarrier),
            Aarch64,
        )),
        "pause" => Contract(AsmInstructionContract::without_side_effects(
            SchedulingHint(SpinPause),
            X86_64,
        )),
        "yield" => Contract(AsmInstructionContract::without_side_effects(
            SchedulingHint(Yield),
            Aarch64,
        )),
        "nop" => Contract(AsmInstructionContract::without_side_effects(
            SchedulingHint(Nop),
            Any,
        )),
        "wfe" => Contract(AsmInstructionContract::without_side_effects(
            SchedulingHint(WaitForEvent),
            Aarch64,
        )),
        "wfi" => Contract(AsmInstructionContract::without_side_effects(
            SchedulingHint(WaitForInterrupt),
            Aarch64,
        )),
        "sev" => Contract(AsmInstructionContract::without_side_effects(
            SchedulingHint(SendEvent),
            Aarch64,
        )),
        "sevl" => Contract(AsmInstructionContract::without_side_effects(
            SchedulingHint(SendEventLocal),
            Aarch64,
        )),
        "wbinvd" => Contract(AsmInstructionContract::machine_authority(
            CacheOperation(AsmCacheOperationKind::WriteBackInvalidate),
            X86_64,
            NO_OPERANDS,
            NO_CLOBBERS,
        )),
        "invd" => Contract(AsmInstructionContract::machine_authority(
            CacheOperation(AsmCacheOperationKind::Invalidate),
            X86_64,
            NO_OPERANDS,
            NO_CLOBBERS,
        )),
        "wbnoinvd" => Contract(AsmInstructionContract::machine_authority(
            CacheOperation(AsmCacheOperationKind::WriteBackNoInvalidate),
            X86_64,
            NO_OPERANDS,
            NO_CLOBBERS,
        )),
        "sgdt" | "lgdt" => Contract(AsmInstructionContract::machine_authority(
            AsmInstructionShape::GlobalDescriptorTable(if mnemonic == "sgdt" {
                AsmGlobalDescriptorTableOperation::Store
            } else {
                AsmGlobalDescriptorTableOperation::Load
            }),
            X86_64,
            if mnemonic == "sgdt" {
                GDTR_STORE_OPERANDS
            } else {
                GDTR_LOAD_OPERANDS
            },
            IDT_DESCRIPTOR_CLOBBERS,
        )),
        "lidt" => Contract(AsmInstructionContract {
            availability: DeriverOnly,
            shape: DescriptorTableLoad,
            target: X86_64,
            required_authority: IdtControlAuthority,
            operands: IDT_DESCRIPTOR_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: IDT_DESCRIPTOR_CLOBBERS,
        }),
        "fxsave64" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: AsmInstructionShape::FxState(AsmFxStateOperation::Save),
            target: X86_64,
            required_authority: NoAuthority,
            operands: FXSAVE_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: FXSTATE_CLOBBERS,
        }),
        "fxrstor64" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: AsmInstructionShape::FxState(AsmFxStateOperation::Restore),
            target: X86_64,
            required_authority: NoAuthority,
            operands: FXRSTOR_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: FXSTATE_CLOBBERS,
        }),
        "iretq" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: AsmInstructionShape::PrivilegeExit(AsmPrivilegeExitKind::InterruptReturn),
            target: X86_64,
            required_authority: MachineAndInterruptControl,
            operands: IRETQ_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: RestoreInterruptFlag,
            flags_data_flow: RestoreFlags,
            clobbers: NO_CLOBBERS,
        }),
        "sysret" | "sysretq" => Contract(AsmInstructionContract {
            availability: UserChecked,
            shape: AsmInstructionShape::PrivilegeExit(AsmPrivilegeExitKind::SystemReturn),
            target: X86_64,
            required_authority: MachineAndInterruptControl,
            operands: SYSRET_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: RestoreInterruptFlag,
            flags_data_flow: RestoreFlags,
            clobbers: SYSRET_CLOBBERS,
        }),
        "eret" => Contract(AsmInstructionContract {
            availability: DeriverOnly,
            shape: DerivedExit,
            target: Aarch64,
            required_authority: MachineOwner,
            operands: NO_OPERANDS,
            memory_ordering: NoOrdering,
            interrupt_flag_effect: NoInterruptChange,
            flags_data_flow: NoFlagsDataFlow,
            clobbers: NO_CLOBBERS,
        }),
        "ret" => Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::CheckedReturn,
            Any,
        )),
        "retq" | "retn" | "retw" | "retaa" | "retab" | "retf" | "lret" | "iret" | "iretd"
        | "iretw" | "call" | "callq" | "callf" | "lcall" | "jmpq" | "jmpf" | "jmpl" | "ljmp"
        | "ljmpl" | "br" | "blr" | "bl" | "bx" | "blx" | "bc" | "braa" | "brab" | "braaz"
        | "brabz" | "blraa" | "blrab" | "blraaz" | "blrabz" | "eretaa" | "eretab" | "drps"
        | "cbz" | "cbnz" | "tbz" | "tbnz" | "loop" | "loope" | "loopne" | "loopz" | "loopnz"
        | "jcxz" | "jecxz" | "jrcxz" | "int1" | "int3" | "into" => Refused(HiddenControlExit),
        "mov" | "movq" => Contract(AsmInstructionContract::without_side_effects(
            RegisterMove,
            Any,
        )),
        "lea" => Contract(AsmInstructionContract::without_side_effects(
            AsmInstructionShape::EffectiveAddress,
            X86_64,
        )),
        "ldpsw" | "ldnp" | "stnp" | "push" | "pop" | "pushq" | "popq" | "pushw" | "pushl"
        | "pushf" | "pushfd" | "pusha" | "pushal" | "pushad" | "popa" | "popal" | "popad"
        | "popw" | "popl" | "popf" | "popfd" | "enter" | "leave" | "ldtr" | "ldtrb" | "ldtrh"
        | "ldtrsb" | "ldtrsh" | "ldtrsw" | "sttr" | "sttrb" | "sttrh" | "ldapr" | "ldaprb"
        | "ldaprh" | "ldaprsb" | "ldaprsh" | "ldaprsw" | "ldapur" | "ldapurb" | "ldapurh"
        | "ldapursb" | "ldapursh" | "ldapursw" | "stlur" | "stlurb" | "stlurh" | "ldlar"
        | "ldlarb" | "ldlarh" | "stllr" | "stllrb" | "stllrh" | "ldxr" | "ldxrb" | "ldxrh"
        | "stxr" | "stxrb" | "stxrh" | "ldax" | "ldaxr" | "ldaxrb" | "ldaxrh" | "stlxr"
        | "stlxrb" | "stlxrh" | "ldxp" | "stxp" | "ldaxp" | "stlxp" | "ldar" | "ldarb"
        | "ldarh" | "stlr" | "stlrb" | "stlrh" | "ld64b" | "st64b" | "st64bv" | "st64bv0"
        | "ld1" | "st1" | "ld2" | "st2" | "ld3" | "st3" | "ld4" | "st4" | "ld1r" | "ld2r"
        | "ld3r" | "ld4r" | "swpb" | "swph" | "swpab" | "swpah" | "swpalb" | "swpalh" | "swplb"
        | "swplh" | "casb" | "cash" | "casab" | "casah" | "caslb" | "caslh" | "casalb"
        | "casalh" | "casp" | "caspa" | "caspal" | "caspl" | "ldaddb" | "ldaddh" | "ldaddab"
        | "ldaddah" | "ldaddlb" | "ldaddlh" | "ldaddalb" | "ldaddalh" | "ldclrb" | "ldclrh"
        | "ldclrab" | "ldclrah" | "ldclrlb" | "ldclrlh" | "ldclralb" | "ldclralh" | "ldeorb"
        | "ldeorh" | "ldeorab" | "ldeorah" | "ldeorlb" | "ldeorlh" | "ldeoralb" | "ldeoralh"
        | "ldsetb" | "ldseth" | "ldsetab" | "ldsetah" | "ldsetlb" | "ldsetlh" | "ldsetalb"
        | "ldsetalh" | "ldsmax" | "ldsmaxb" | "ldsmaxh" | "ldsmaxa" | "ldsmaxab" | "ldsmaxah"
        | "ldsmaxl" | "ldsmaxlb" | "ldsmaxlh" | "ldsmaxal" | "ldsmaxalb" | "ldsmaxalh"
        | "ldsmin" | "ldsminb" | "ldsminh" | "ldsmina" | "ldsminab" | "ldsminah" | "ldsminl"
        | "ldsminlb" | "ldsminlh" | "ldsminal" | "ldsminalb" | "ldsminalh" | "ldumax"
        | "ldumaxb" | "ldumaxh" | "ldumaxa" | "ldumaxab" | "ldumaxah" | "ldumaxl" | "ldumaxlb"
        | "ldumaxlh" | "ldumaxal" | "ldumaxalb" | "ldumaxalh" | "ldumin" | "lduminb"
        | "lduminh" | "ldumina" | "lduminab" | "lduminah" | "lduminl" | "lduminlb" | "lduminlh"
        | "lduminal" | "lduminalb" | "lduminalh" | "staddb" | "staddh" | "staddlb" | "staddlh"
        | "stclrb" | "stclrh" | "stclrlb" | "stclrlh" | "steorb" | "steorh" | "steorlb"
        | "steorlh" | "stsetb" | "stseth" | "stsetlb" | "stsetlh" | "stsmax" | "stsmaxb"
        | "stsmaxh" | "stsmaxl" | "stsmaxlb" | "stsmaxlh" | "stsmin" | "stsminb" | "stsminh"
        | "stsminl" | "stsminlb" | "stsminlh" | "stumax" | "stumaxb" | "stumaxh" | "stumaxl"
        | "stumaxlb" | "stumaxlh" | "stumin" | "stuminb" | "stuminh" | "stuminl" | "stuminlb"
        | "stuminlh" | "xadd" | "cmpxchg" | "cmpxchg8b" | "cmpxchg16b" | "xlat" | "xlatb"
        | "lds" | "les" | "lss" | "lfs" | "lgs" | "sidt" | "movnti" | "movntq" | "movntdq"
        | "movntdqa" | "bound" | "fxsave" | "fxrstor" | "xsave" | "xsavec" | "xsaves"
        | "xsaveopt" | "xrstor" | "xrstors" | "movs" | "movsb" | "movsw" | "movsq" | "lods"
        | "lodsb" | "lodsw" | "lodsq" | "lodsd" | "stos" | "stosb" | "stosw" | "stosq"
        | "stosd" | "scas" | "scasb" | "scasw" | "scasq" | "scasd" | "cmps" | "cmpsb" | "cmpsw"
        | "cmpsq" | "ins" | "outs" | "insb" | "insw" | "insd" | "outsb" | "outsw" | "outsd" => {
            Refused(UnmodeledMemoryAccess)
        }
        _ => return None,
    };
    Some(entry)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86FlagsEnvironment {
    rflags: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86FlagsEnvironmentError;

impl core::fmt::Display for X86FlagsEnvironmentError {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter.write_str("invalid x86 flags environment: reserved RFLAGS bits")
    }
}

impl X86FlagsEnvironment {
    // Bit 1 is architecturally fixed-1 in RFLAGS; `!0x3f7fd7` rejects all
    // reserved bits above bit 21 and the reserved gaps below it.
    pub fn new(rflags: u64) -> Result<Self, X86FlagsEnvironmentError> {
        if rflags & 2 == 0 || rflags & !0x3f7fd7 != 0 {
            return Err(X86FlagsEnvironmentError);
        }
        Ok(Self { rflags })
    }

    // Clears RF (bit 16) and VM (bit 17) to match x86-64 `PUSHFQ` semantics.
    pub fn snapshot(self) -> u64 {
        self.rflags & !((1 << 16) | (1 << 17))
    }

    // `0x8d5` masks the six arithmetic status flags: CF(0), PF(2), AF(4),
    // ZF(6), SF(7), and OF(11).
    pub fn restore_arithmetic_bits(&mut self, image: u64) {
        const ARITHMETIC: u64 = 0x8d5;
        self.rflags = (self.rflags & !ARITHMETIC) | (image & ARITHMETIC);
    }
}

#[cfg(test)]
mod tests;
