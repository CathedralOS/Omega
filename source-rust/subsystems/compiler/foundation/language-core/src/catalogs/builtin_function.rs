/*
    Closed identities for compiler-installed functions. The function ordinal indexes
    this catalog. Source resolution installs the catalog after the built-in types
    in the root namespace.
*/
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum BuiltinFunction {
    /*
        Unnameable execution identities selected only by admitted floating
        requirements. Ordinary library helpers have no builtin source identity.
    */
    FloatMaximum,
    FloatMinimum,
    FloatSquareRoot,
    /*
        `hlt`: the x86 privileged halt instruction as a known-contract
        asm intrinsic (wiki/spec/build/permissions.md). Reaches the
        canonical `MachineControl` service. The `#` in the symbol name is not an
        identifier character, so the intrinsic is UNNAMEABLE from source --
        only the parser's asm-block desugar can reference it.
    */
    AsmHlt,
    /*
        `out <port>, <value>`: x86 port write (`out dx, al`). Reaches
        the canonical `PortIo` service. Unnameable from source (see AsmHlt).
    */
    AsmPortOut,
    /*
        `in <destination>, <port>`: x86 port read (`in al, dx`).
        Reaches the canonical `PortIo` service. Unnameable from source (see AsmHlt).
    */
    AsmPortIn,
    /*
        x86 memory-ordering fences. They are unnameable zero-operand asm
        intrinsics and carry no service-reach effect.
    */
    AsmLoadFence,
    AsmStoreFence,
    AsmFullFence,
    AsmAarch64LoadFence,
    AsmAarch64StoreFence,
    AsmAarch64FullFence,
    /*
        x86 interrupt-enable flag control. Both are unnameable, zero-operand
        asm intrinsics with canonical `MachineControl` reach.
    */
    AsmDisableInterrupts,
    AsmEnableInterrupts,
    /*
        Compiler-balanced RFLAGS snapshot/restore intrinsics. The source
        spelling uses explicit u64 places; raw stack-mutating push/pop is not
        an admitted intrinsic.
    */
    AsmSnapshotFlags,
    AsmRestoreFlags,
    /*
        Structured x86 model-specific-register access. `rdmsr` returns a u64;
        `wrmsr` consumes a u32 index and u64 value. Both are unnameable
        machine-control intrinsics.
    */
    AsmReadMsr,
    AsmWriteMsr,
    AsmReadCr0,
    AsmReadCr2,
    AsmReadCr3,
    AsmReadCr4,
    AsmWriteCr0,
    AsmWriteCr3,
    AsmWriteCr4,
    /*
        Instruction-stream serialization and scheduling-hint directives
        (`serialize`/`isb`, `pause`/`yield`/`nop`, AArch64
        `wfe`/`wfi`/`sev`/`sevl`). Zero-operand asm intrinsics with no
        service-reach effect and no modeled machine-state write; legal
        pipeline behavior is pinned by the catalog contract.
    */
    AsmSerialize,
    AsmInstructionSyncBarrier,
    AsmSpinPause,
    AsmYieldHint,
    AsmNop,
    AsmWaitForEvent,
    AsmWaitForInterrupt,
    AsmSendEvent,
    AsmSendEventLocal,
    /*
        x86 cache-maintenance operations (`wbinvd`/`invd`/`wbnoinvd`):
        serializing privileged operations that act on the cache hierarchy
        rather than a modeled place. Each reaches the canonical
        `MachineControl` service and requires machine-owner authority.
        Unnameable from source (see AsmHlt).
    */
    AsmWriteBackInvalidate,
    AsmInvalidate,
    AsmWriteBackNoInvalidate,
    /*
        AArch64 system-register access (`read_sctlr_el1 dst` /
        `write_sctlr_el1 src` lowers to `mrs`/`msr`): each reaches the
        canonical `MachineControl` service and requires machine-owner
        authority. Syndrome registers (ESR/FAR) are read-only in the catalog.
        Unnameable from source (see AsmHlt).
    */
    AsmReadSctlrEl1,
    AsmReadTcrEl1,
    AsmReadTtbr0El1,
    AsmReadTtbr1El1,
    AsmReadMairEl1,
    AsmReadVbarEl1,
    AsmReadTpidrEl1,
    AsmReadEsrEl1,
    AsmReadFarEl1,
    AsmWriteSctlrEl1,
    AsmWriteTcrEl1,
    AsmWriteTtbr0El1,
    AsmWriteTtbr1El1,
    AsmWriteMairEl1,
    AsmWriteVbarEl1,
    AsmWriteTpidrEl1,
    /*
        Internal unary predicate used only by selected named-float plans. The The
        `#` keeps it unnameable from source during the provider migration.
    */
    FloatIsNan,
    /*
        Internal ternary operations selected only by exact named-float plans.
        Separate symbols retain the source format after expression tables copy
        the checked call into state-local lowering tables.
    */
    FloatMultiplyThenAddF32,
    FloatMultiplyThenAddF64,
    FloatFusedMultiplyAddF32,
    FloatFusedMultiplyAddF64,
    FloatIsFinite,
    FloatIsInfinite,
    FloatIsNormal,
    FloatIsSubnormal,
    FloatClassifyF32,
    FloatClassifyF64,
    /*
        Proof-only callable-entry versioning for content-conservation
        contracts. This is source-nameable as contextual `old(place)` only in
        proof facts and never has a runtime implementation.
    */
    ContentOld,
    /*
        Proof-only partial n-ary composition for the compiler-owned content
        algebras. Validation selects the algebra from the exact projection
        terms; packages cannot implement or override this operation.
    */
    ContentSeparate,
    /*
        Internal binary operations selected only by exact directed-float plans.
        The format and rounding direction remain explicit in the symbol after
        state-local expression copying. These append to the stable builtin
        ordinal sequence rather than renumbering existing content operations.
    */
    FloatAddTowardZeroF32,
    FloatAddTowardZeroF64,
    FloatAddTowardPositiveF32,
    FloatAddTowardPositiveF64,
    FloatAddTowardNegativeF32,
    FloatAddTowardNegativeF64,
    FloatSubtractTowardZeroF32,
    FloatSubtractTowardZeroF64,
    FloatSubtractTowardPositiveF32,
    FloatSubtractTowardPositiveF64,
    FloatSubtractTowardNegativeF32,
    FloatSubtractTowardNegativeF64,
    FloatMultiplyTowardZeroF32,
    FloatMultiplyTowardZeroF64,
    FloatMultiplyTowardPositiveF32,
    FloatMultiplyTowardPositiveF64,
    FloatMultiplyTowardNegativeF32,
    FloatMultiplyTowardNegativeF64,
    FloatDivideTowardZeroF32,
    FloatDivideTowardZeroF64,
    FloatDivideTowardPositiveF32,
    FloatDivideTowardPositiveF64,
    FloatDivideTowardNegativeF32,
    FloatDivideTowardNegativeF64,
    FloatSqrtTowardZeroF32,
    FloatSqrtTowardZeroF64,
    FloatSqrtTowardPositiveF32,
    FloatSqrtTowardPositiveF64,
    FloatSqrtTowardNegativeF32,
    FloatSqrtTowardNegativeF64,
    FloatFusedMultiplyAddTowardZeroF32,
    FloatFusedMultiplyAddTowardZeroF64,
    FloatFusedMultiplyAddTowardPositiveF32,
    FloatFusedMultiplyAddTowardPositiveF64,
    FloatFusedMultiplyAddTowardNegativeF32,
    FloatFusedMultiplyAddTowardNegativeF64,
    /*
        Total, proof-only projection of a fixed-width integer or address into
        mathematical Int. This has no callable implementation or runtime ABI.
    */
    IntegerEmbed,
    AsmStoreGdtr,
    AsmLoadGdtr,
    AddressOf,
    CodeLayout,
    QuotientLift,
    QuotientDefine,
    // The level grammar selects these only inside foundation universe sorts.
    LevelMaximum,
    LevelSuccessor,
    /// Proof-only difference in the algebra of an exact content projection.
    ContentResidual,
    /*
        Checked x86-64 privilege-transition exits (`iretq`, `sysret`/`sysretq`)
        and unprivileged 512-byte FPU/SSE/MXCSR state save/restore
        (`fxsave64`/`fxrstor64`). Unnameable from source (`asm#` prefix).
    */
    AsmInterruptReturn,
    AsmSystemReturn,
    AsmFxSave64,
    AsmFxRstor64,
    /// `swapgs`: exchanges active `GS.base` and `IA32_KERNEL_GS_BASE`
    /// on x86-64 privilege boundaries under `MachineControl`. Unnameable from source.
    AsmSwapGs,
    /// `int N`: invokes an admitted x86-64 software interrupt vector (`CD ib`)
    /// under `MachineControl + InterruptControl`. Unnameable from source.
    AsmSoftwareInterrupt,
    /// `inw dst, port`, `outw port, val`, `inl dst, port`,
    /// `outl port, val`: 16-bit and 32-bit x86-64 port I/O under `PortIo`.
    AsmPortIn16,
    AsmPortOut16,
    AsmPortIn32,
    AsmPortOut32,
    /// `rdtsc dst`: reads the unprivileged 64-bit x86-64 timestamp counter.
    AsmReadTsc,
    CpuPause,
    PrefetchReadT0,
    PrefetchReadNta,
}

macro_rules! define_builtin_roster {
    ($(($index:literal, $variant:ident, $spelling:literal)),+ $(,)?) => {
        pub const COUNT: usize = 126;

        /*
            The closed inventory in slot order: every compiler-installed builtin
            function paired with its exact spelling. The array position is the
            slot ordinal ([`Self::ordinal`]) and the root-child slot the symbol
            table installs, so ordinals, spellings and symbol rows all read this
            one roster instead of parallel transcriptions of it.

            Package review evidence records a builtin function by this ordinal,
            so the roster is append-only: a new builtin takes the next free slot
            at the end, never a position beside its relatives, or recorded
            evidence would silently decode as a different function.
        */
        pub const ALL: [(Self, &'static str); Self::COUNT] = [
            $((Self::$variant, $spelling)),+
        ];

        pub const fn from_ordinal(ordinal: usize) -> Option<Self> {
            match ordinal {
                $($index => Some(Self::$variant),)+
                _ => None,
            }
        }

        /*
            The builtin function spelled `name`, or `None` when no compiler-installed
            function carries that name. Stages that only hold a call's target
            spelling ask here instead of keeping their own copy of the names.
        */
        pub fn from_name(name: &str) -> Option<Self> {
            match name {
                $($spelling => Some(Self::$variant),)+
                _ => None,
            }
        }

        /*
            The installation spelling paired with this function in the closed
            inventory.
        */
        pub const fn name(self) -> &'static str {
            match self {
                $(Self::$variant => $spelling,)+
            }
        }

        /*
            The function's slot ordinal: its position in [`Self::ALL`], which is
            also the root-child slot `builtin_function_symbol` resolves.
        */
        pub const fn ordinal(self) -> usize {
            match self {
                $(Self::$variant => $index,)+
            }
        }
    };
}

impl BuiltinFunction {
    define_builtin_roster! {
        (0, FloatMaximum, "float#maximum"),
        (1, FloatMinimum, "float#minimum"),
        (2, FloatSquareRoot, "float#square_root"),
        (3, AsmHlt, "asm#hlt"),
        (4, AsmPortOut, "asm#port_out"),
        (5, AsmPortIn, "asm#port_in"),
        (6, AsmLoadFence, "asm#lfence"),
        (7, AsmStoreFence, "asm#sfence"),
        (8, AsmFullFence, "asm#mfence"),
        (9, AsmDisableInterrupts, "asm#cli"),
        (10, AsmEnableInterrupts, "asm#sti"),
        (11, AsmSnapshotFlags, "asm#pushfq"),
        (12, AsmRestoreFlags, "asm#popfq"),
        (13, AsmReadMsr, "asm#rdmsr"),
        (14, AsmWriteMsr, "asm#wrmsr"),
        (15, AsmReadCr0, "asm#read_cr0"),
        (16, AsmReadCr2, "asm#read_cr2"),
        (17, AsmReadCr3, "asm#read_cr3"),
        (18, AsmReadCr4, "asm#read_cr4"),
        (19, AsmWriteCr0, "asm#write_cr0"),
        (20, AsmWriteCr3, "asm#write_cr3"),
        (21, AsmWriteCr4, "asm#write_cr4"),
        (22, FloatIsNan, "float#is_nan"),
        (23, FloatMultiplyThenAddF32, "float#multiply_then_add_f32"),
        (24, FloatMultiplyThenAddF64, "float#multiply_then_add_f64"),
        (25, FloatFusedMultiplyAddF32, "float#fused_multiply_add_f32"),
        (26, FloatFusedMultiplyAddF64, "float#fused_multiply_add_f64"),
        (27, FloatIsFinite, "float#is_finite"),
        (28, FloatIsInfinite, "float#is_infinite"),
        (29, FloatIsNormal, "float#is_normal"),
        (30, FloatIsSubnormal, "float#is_subnormal"),
        (31, FloatClassifyF32, "float#classify_f32"),
        (32, FloatClassifyF64, "float#classify_f64"),
        (33, ContentOld, "old"),
        (34, ContentSeparate, "separate"),
        (35, FloatAddTowardZeroF32, "float#add_toward_zero_f32"),
        (36, FloatAddTowardZeroF64, "float#add_toward_zero_f64"),
        (37, FloatAddTowardPositiveF32, "float#add_toward_positive_f32"),
        (38, FloatAddTowardPositiveF64, "float#add_toward_positive_f64"),
        (39, FloatAddTowardNegativeF32, "float#add_toward_negative_f32"),
        (40, FloatAddTowardNegativeF64, "float#add_toward_negative_f64"),
        (41, FloatSubtractTowardZeroF32, "float#subtract_toward_zero_f32"),
        (42, FloatSubtractTowardZeroF64, "float#subtract_toward_zero_f64"),
        (43, FloatSubtractTowardPositiveF32, "float#subtract_toward_positive_f32"),
        (44, FloatSubtractTowardPositiveF64, "float#subtract_toward_positive_f64"),
        (45, FloatSubtractTowardNegativeF32, "float#subtract_toward_negative_f32"),
        (46, FloatSubtractTowardNegativeF64, "float#subtract_toward_negative_f64"),
        (47, FloatMultiplyTowardZeroF32, "float#multiply_toward_zero_f32"),
        (48, FloatMultiplyTowardZeroF64, "float#multiply_toward_zero_f64"),
        (49, FloatMultiplyTowardPositiveF32, "float#multiply_toward_positive_f32"),
        (50, FloatMultiplyTowardPositiveF64, "float#multiply_toward_positive_f64"),
        (51, FloatMultiplyTowardNegativeF32, "float#multiply_toward_negative_f32"),
        (52, FloatMultiplyTowardNegativeF64, "float#multiply_toward_negative_f64"),
        (53, FloatDivideTowardZeroF32, "float#divide_toward_zero_f32"),
        (54, FloatDivideTowardZeroF64, "float#divide_toward_zero_f64"),
        (55, FloatDivideTowardPositiveF32, "float#divide_toward_positive_f32"),
        (56, FloatDivideTowardPositiveF64, "float#divide_toward_positive_f64"),
        (57, FloatDivideTowardNegativeF32, "float#divide_toward_negative_f32"),
        (58, FloatDivideTowardNegativeF64, "float#divide_toward_negative_f64"),
        (59, FloatSqrtTowardZeroF32, "float#sqrt_toward_zero_f32"),
        (60, FloatSqrtTowardZeroF64, "float#sqrt_toward_zero_f64"),
        (61, FloatSqrtTowardPositiveF32, "float#sqrt_toward_positive_f32"),
        (62, FloatSqrtTowardPositiveF64, "float#sqrt_toward_positive_f64"),
        (63, FloatSqrtTowardNegativeF32, "float#sqrt_toward_negative_f32"),
        (64, FloatSqrtTowardNegativeF64, "float#sqrt_toward_negative_f64"),
        (65, FloatFusedMultiplyAddTowardZeroF32, "float#fused_multiply_add_toward_zero_f32"),
        (66, FloatFusedMultiplyAddTowardZeroF64, "float#fused_multiply_add_toward_zero_f64"),
        (67, FloatFusedMultiplyAddTowardPositiveF32, "float#fused_multiply_add_toward_positive_f32"),
        (68, FloatFusedMultiplyAddTowardPositiveF64, "float#fused_multiply_add_toward_positive_f64"),
        (69, FloatFusedMultiplyAddTowardNegativeF32, "float#fused_multiply_add_toward_negative_f32"),
        (70, FloatFusedMultiplyAddTowardNegativeF64, "float#fused_multiply_add_toward_negative_f64"),
        (71, IntegerEmbed, "embed"),
        (72, AsmSerialize, "asm#serialize"),
        (73, AsmInstructionSyncBarrier, "asm#isb"),
        (74, AsmSpinPause, "asm#pause"),
        (75, AsmYieldHint, "asm#yield"),
        (76, AsmWriteBackInvalidate, "asm#wbinvd"),
        (77, AsmInvalidate, "asm#invd"),
        (78, AsmWriteBackNoInvalidate, "asm#wbnoinvd"),
        (79, AsmNop, "asm#nop"),
        (80, AsmWaitForEvent, "asm#wfe"),
        (81, AsmWaitForInterrupt, "asm#wfi"),
        (82, AsmSendEvent, "asm#sev"),
        (83, AsmSendEventLocal, "asm#sevl"),
        (84, AsmReadSctlrEl1, "asm#read_sctlr_el1"),
        (85, AsmReadTcrEl1, "asm#read_tcr_el1"),
        (86, AsmReadTtbr0El1, "asm#read_ttbr0_el1"),
        (87, AsmReadTtbr1El1, "asm#read_ttbr1_el1"),
        (88, AsmReadMairEl1, "asm#read_mair_el1"),
        (89, AsmReadVbarEl1, "asm#read_vbar_el1"),
        (90, AsmReadTpidrEl1, "asm#read_tpidr_el1"),
        (91, AsmReadEsrEl1, "asm#read_esr_el1"),
        (92, AsmReadFarEl1, "asm#read_far_el1"),
        (93, AsmWriteSctlrEl1, "asm#write_sctlr_el1"),
        (94, AsmWriteTcrEl1, "asm#write_tcr_el1"),
        (95, AsmWriteTtbr0El1, "asm#write_ttbr0_el1"),
        (96, AsmWriteTtbr1El1, "asm#write_ttbr1_el1"),
        (97, AsmWriteMairEl1, "asm#write_mair_el1"),
        (98, AsmWriteVbarEl1, "asm#write_vbar_el1"),
        (99, AsmWriteTpidrEl1, "asm#write_tpidr_el1"),
        /* Slots 100..=102: appended after the published 0..=99 roster. */
        (100, AsmAarch64LoadFence, "asm#dmb_ld"),
        (101, AsmAarch64StoreFence, "asm#dmb_st"),
        (102, AsmAarch64FullFence, "asm#dmb_sy"),
        (103, AsmStoreGdtr, "asm#sgdt"),
        (104, AsmLoadGdtr, "asm#lgdt"),
        (105, AddressOf, "address_of"),
        (106, CodeLayout, "code_layout"),
        (107, QuotientLift, "Quotient::lift"),
        (108, QuotientDefine, "Quotient::define"),
        (109, LevelMaximum, "level#max"),
        (110, LevelSuccessor, "level#succ"),
        (111, ContentResidual, "residual"),
        (112, AsmInterruptReturn, "asm#iretq"),
        (113, AsmSystemReturn, "asm#sysretq"),
        (114, AsmFxSave64, "asm#fxsave64"),
        (115, AsmFxRstor64, "asm#fxrstor64"),
        (116, AsmSwapGs, "asm#swapgs"),
        (117, AsmSoftwareInterrupt, "asm#int"),
        (118, AsmPortIn16, "asm#port_in16"),
        (119, AsmPortOut16, "asm#port_out16"),
        (120, AsmPortIn32, "asm#port_in32"),
        (121, AsmPortOut32, "asm#port_out32"),
        (122, AsmReadTsc, "asm#rdtsc"),
        (123, CpuPause, "cpu#pause"),
        (124, PrefetchReadT0, "cpu#prefetch_read_t0"),
        (125, PrefetchReadNta, "cpu#prefetch_read_nta"),
    }

    /// Each source form checks its operands at the operation that owns it.
    /// Ordinary callable names follow lexical resolution. Universe operators
    /// receive their identities only in the level grammar of a foundation sort.
    pub const fn is_source_special_form(self) -> bool {
        matches!(
            self,
            Self::AddressOf
                | Self::CodeLayout
                | Self::QuotientLift
                | Self::QuotientDefine
                | Self::LevelMaximum
                | Self::LevelSuccessor
        )
    }

    /*
        Whether this builtin is one of the value-position asm intrinsics
        (`in`, `inw`, `inl`, `pushfq`, `rdmsr`, `rdtsc`): the parser desugars
        the instruction to `<dest> = asm#...(..)`, so the call yields a value
        in expression position where every other asm intrinsic is a statement
        call. A receiverless value call to one of these is therefore not an
        unresolved machine call. The control- and system-register reads
        (`read_crN`, `read_<sysreg>`) are value-position too, but their names,
        mnemonics and operand contracts are owned by
        `language_core::inline_assembly`'s register catalogs, which the same
        sites ask beside this predicate.
    */
    pub const fn is_value_position_asm_intrinsic(self) -> bool {
        matches!(
            self,
            Self::AsmPortIn
                | Self::AsmPortIn16
                | Self::AsmPortIn32
                | Self::AsmSnapshotFlags
                | Self::AsmReadMsr
                | Self::AsmReadTsc
        )
    }

    /*
        Unnameable selected floating operations, predicates, classifications, and
        every directed-rounding arithmetic and fused-multiply-add spelling.
        Classifiers list the family once; consumers select membership only.
    */
    pub const fn is_float_family(self) -> bool {
        matches!(
            self,
            Self::FloatMaximum
                | Self::FloatMinimum
                | Self::FloatSquareRoot
                | Self::FloatIsNan
                | Self::FloatMultiplyThenAddF32
                | Self::FloatMultiplyThenAddF64
                | Self::FloatFusedMultiplyAddF32
                | Self::FloatFusedMultiplyAddF64
                | Self::FloatIsFinite
                | Self::FloatIsInfinite
                | Self::FloatIsNormal
                | Self::FloatIsSubnormal
                | Self::FloatClassifyF32
                | Self::FloatClassifyF64
                | Self::FloatAddTowardZeroF32
                | Self::FloatAddTowardZeroF64
                | Self::FloatAddTowardPositiveF32
                | Self::FloatAddTowardPositiveF64
                | Self::FloatAddTowardNegativeF32
                | Self::FloatAddTowardNegativeF64
                | Self::FloatSubtractTowardZeroF32
                | Self::FloatSubtractTowardZeroF64
                | Self::FloatSubtractTowardPositiveF32
                | Self::FloatSubtractTowardPositiveF64
                | Self::FloatSubtractTowardNegativeF32
                | Self::FloatSubtractTowardNegativeF64
                | Self::FloatMultiplyTowardZeroF32
                | Self::FloatMultiplyTowardZeroF64
                | Self::FloatMultiplyTowardPositiveF32
                | Self::FloatMultiplyTowardPositiveF64
                | Self::FloatMultiplyTowardNegativeF32
                | Self::FloatMultiplyTowardNegativeF64
                | Self::FloatDivideTowardZeroF32
                | Self::FloatDivideTowardZeroF64
                | Self::FloatDivideTowardPositiveF32
                | Self::FloatDivideTowardPositiveF64
                | Self::FloatDivideTowardNegativeF32
                | Self::FloatDivideTowardNegativeF64
                | Self::FloatSqrtTowardZeroF32
                | Self::FloatSqrtTowardZeroF64
                | Self::FloatSqrtTowardPositiveF32
                | Self::FloatSqrtTowardPositiveF64
                | Self::FloatSqrtTowardNegativeF32
                | Self::FloatSqrtTowardNegativeF64
                | Self::FloatFusedMultiplyAddTowardZeroF32
                | Self::FloatFusedMultiplyAddTowardZeroF64
                | Self::FloatFusedMultiplyAddTowardPositiveF32
                | Self::FloatFusedMultiplyAddTowardPositiveF64
                | Self::FloatFusedMultiplyAddTowardNegativeF32
                | Self::FloatFusedMultiplyAddTowardNegativeF64
        )
    }

    /// Instruction-bearing intrinsics are a closed set of builtin variants.
    pub const fn is_asm_intrinsic(self) -> bool {
        matches!(
            self,
            Self::AsmHlt
                | Self::AsmPortOut
                | Self::AsmPortIn
                | Self::AsmLoadFence
                | Self::AsmStoreFence
                | Self::AsmFullFence
                | Self::AsmDisableInterrupts
                | Self::AsmEnableInterrupts
                | Self::AsmSnapshotFlags
                | Self::AsmRestoreFlags
                | Self::AsmReadMsr
                | Self::AsmWriteMsr
                | Self::AsmReadCr0
                | Self::AsmReadCr2
                | Self::AsmReadCr3
                | Self::AsmReadCr4
                | Self::AsmWriteCr0
                | Self::AsmWriteCr3
                | Self::AsmWriteCr4
                | Self::AsmSerialize
                | Self::AsmInstructionSyncBarrier
                | Self::AsmSpinPause
                | Self::AsmYieldHint
                | Self::AsmWriteBackInvalidate
                | Self::AsmInvalidate
                | Self::AsmWriteBackNoInvalidate
                | Self::AsmNop
                | Self::AsmWaitForEvent
                | Self::AsmWaitForInterrupt
                | Self::AsmSendEvent
                | Self::AsmSendEventLocal
                | Self::AsmReadSctlrEl1
                | Self::AsmReadTcrEl1
                | Self::AsmReadTtbr0El1
                | Self::AsmReadTtbr1El1
                | Self::AsmReadMairEl1
                | Self::AsmReadVbarEl1
                | Self::AsmReadTpidrEl1
                | Self::AsmReadEsrEl1
                | Self::AsmReadFarEl1
                | Self::AsmWriteSctlrEl1
                | Self::AsmWriteTcrEl1
                | Self::AsmWriteTtbr0El1
                | Self::AsmWriteTtbr1El1
                | Self::AsmWriteMairEl1
                | Self::AsmWriteVbarEl1
                | Self::AsmWriteTpidrEl1
                | Self::AsmAarch64LoadFence
                | Self::AsmAarch64StoreFence
                | Self::AsmAarch64FullFence
                | Self::AsmStoreGdtr
                | Self::AsmLoadGdtr
                | Self::AsmInterruptReturn
                | Self::AsmSystemReturn
                | Self::AsmFxSave64
                | Self::AsmFxRstor64
                | Self::AsmSwapGs
                | Self::AsmSoftwareInterrupt
                | Self::AsmPortIn16
                | Self::AsmPortOut16
                | Self::AsmPortIn32
                | Self::AsmPortOut32
                | Self::AsmReadTsc
        )
    }
}

#[cfg(test)]
mod tests {
    use super::BuiltinFunction;

    #[test]
    fn direct_lookup_matches_append_only_roster_ordinals_and_spellings() {
        assert_eq!(BuiltinFunction::ALL.len(), BuiltinFunction::COUNT);
        for (expected_ordinal, (function, expected_name)) in BuiltinFunction::ALL.iter().enumerate()
        {
            assert_eq!(function.ordinal(), expected_ordinal);
            assert_eq!(
                BuiltinFunction::from_ordinal(expected_ordinal),
                Some(*function)
            );
            assert_eq!(function.name(), *expected_name);
            assert_eq!(BuiltinFunction::from_name(expected_name), Some(*function));
            assert_eq!(
                function.is_asm_intrinsic(),
                expected_name.starts_with("asm#")
            );
        }
        assert_eq!(BuiltinFunction::from_ordinal(BuiltinFunction::COUNT), None);
        assert_eq!(BuiltinFunction::from_name("not_a_builtin"), None);
    }
}
