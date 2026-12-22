// We maintain the single catalog of bundled `core` declarations that receive
// compiler custody (`SealedIntrinsic`): the compiler, rather than an authored
// body or foreign symbol, supplies their behavior. Every stage that asks
// whether a declaration is compiler-owned queries `SealedIntrinsicCatalog`
// instead of keeping its own file-name or member-name recognizer, so adding or
// removing compiler custody is one row here. During source compilation,
// `match_declaration` resolves the bundled file and classifies the declaration
// before calling the caller's byte-comparison predicate; saved-program
// consumers compare the retained Psi owner revision against the installed
// catalog. Packed-integer SIMD primitives are dispatched directly to
// `PackedIntegerPrimitive` rather than duplicating 312 rows in `ROWS`.

// Scope boundary: matching a row grants identity only; each consumer still
// authenticates the declaration's signature, supply mode, and contracts before
// realizing the operation. Bundled declarations that need identity recognition
// without compiler custody belong in `core_vocabulary`, not here.

// Provenance: the 312 packed-integer/SIMD primitives live in `packed_integer.rs`,
// and catalog consistency tests live in `tests.rs` beside this file.

use crate::bundled_files::BundledFile;
use crate::byte_predicates::ByteSequencePredicate;
use crate::static_interrupts::StaticInterruptOperation;
use std::path::Path;

/// Compiler-supplied operation identified by a catalog row.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SealedIntrinsic {
    /// Core's structural equality synthesis protocol; not an executable primitive.
    EqualityProtocol,
    /// Core equality evidence traits (`EqualImpliesIdentity`, `IdentityImpliesEqual`)
    /// inheriting `Equatable` so `equals` can appear in proof clauses
    /// (wiki/spec/proofs/contracts.md, "Equality bridges and comparison facts").
    EqualityEvidence,
    /// Bodyless machine implemented by the compiler's portable primitive catalog.
    CompilerPrimitive(CompilerPrimitive),
    /// Public `Float`, `F32`, `F64`, or float-to-integer conversion in `float_operations.omg`.
    FloatOperationRequirement,
    /// Opaque `LayoutTarget` data in `layout.omg`.
    LayoutTargetData,
    /// Opaque `LayoutStorage` data in `layout.omg`.
    LayoutStorageData,
    /// `layout_target_facts` snapshot query in `layout.omg`.
    LayoutTargetFacts,
    /// Control transfer handled by the execution engine rather than a foreign provider.
    OwnedActivation(ActivationOperation),
    /// Bounded activation-local storage claim operation in `activation.omg`
    /// (resources/activation_storage.md). Each lowers to its own Terminal
    /// operation; none is a call.
    ActivationClaim(ActivationClaimOperation),
    /// Opaque linear `ActivationClaim` data in `activation.omg`: the
    /// exclusive byte descriptor of one live claim.
    ActivationClaimData,
    /// Releases the backing of an empty core `Run`.
    EmptyRunRelease,
    /// Core identity body that also records a private-slot placement.
    PrivateLayoutPlacement,
    /// Free placed `read`/`write`/`take`/`swap` primitive in `layout.omg`.
    PlacedPrimitive(PlacedPrimitiveOperation),
    /// Sealed placement-lifecycle operation on an `Access` or `Run` profile.
    PlacementLifecycle {
        operation: PlacementOperation,
        content: PlacementContent,
    },
    /// One of the four static-interrupt operations in `static_interrupt.omg`.
    StaticInterrupt(StaticInterruptOperation),
    /// Owned runtime provider wrapper `Provider<R>` in `provider.omg`.
    OwnedProviderData,
    /// `TaskRuntime::start` in `task.omg`.
    TaskRuntimeStart,
    /// `TaskRuntime::try_start` in `task.omg`.
    TaskRuntimeTryStart,
    /// Restricted scalar accessor template in `layout.omg`.
    PlacedAccessorTemplate,
    /// Source trait requirement satisfied by a compiler-owned hosted primitive.
    HostedRequirement(HostedOperation),
    /// Compiler-owned hosted primitive, separate from ordinary provider bodies.
    HostedPrimitive(HostedOperation),
    /// UEFI fixed-image requirement in bundled core source.
    FixedImageRequirement(FixedImageOperation),
    /// Bundled `uefi_x86_64` implementation of a fixed-image requirement.
    FixedImageRealization(FixedImageOperation),
    /// Wasm target primitive requirement in bundled core source.
    WasmRequirement(WasmOperation),
    /// Bundled Wasm target implementation of a Wasm primitive requirement.
    WasmRealization(WasmOperation),
    /// AlphaBootstrapV5 target primitive in bundled core source.
    AlphaPrimitive(AlphaOperation),
    /// Compiler-owned UEFI x86-64 OS handoff terminal edge in bundled core source.
    UefiHandoffTermination(UefiHandoffOperation),
}

impl SealedIntrinsic {
    /// Returns true if specialization publishes a closed copy of the bodyless header.
    pub fn specializes_bodyless_header(self) -> bool {
        matches!(
            self,
            Self::OwnedActivation(_)
                | Self::EmptyRunRelease
                | Self::StaticInterrupt(_)
                | Self::CompilerPrimitive(
                    CompilerPrimitive::RunPartition(_)
                        | CompilerPrimitive::RunSlice(_)
                        | CompilerPrimitive::ByteRun(_)
                        | CompilerPrimitive::ZeroedRun
                        | CompilerPrimitive::CoreResident(_)
                        | CompilerPrimitive::CoreResidentPinnedFieldMut
                        | CompilerPrimitive::CoreEach(_)
                        | CompilerPrimitive::Collection(_)
                )
        )
    }
}

/// Catalog ID only; the machine declaration owns its signature and contract,
/// and each consumer still validates the supplied operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CompilerPrimitive {
    PackedInteger(PackedIntegerPrimitive),
    AtomicFence,
    /// Pure observation of one borrowed byte sequence.
    ByteObservation(ByteSequencePredicate),
    FloatProjection,
    FloatSemantics,
    NaturalRanking,
    Collection(CollectionPrimitive),
    RunPartition(RunPartitionOperation),
    RunSlice(RunSliceOperation),
    ByteRun(ByteRunOperation),
    ZeroedRun,
    CoreResident(CoreResidentOperation),
    CoreResidentPinnedFieldMut,
    CoreEach(CoreEachOperation),
    NativeBorrow(NativeBorrow),
    ScalarBit(ScalarBitPrimitive),
    ByteWordAccess(ByteWordAccessPrimitive),
    CpuHint(CpuHintPrimitive),
    CpuSupports(CpuFeatureArchitecture),
}

/// ISA of an authenticated core CPU capability query.
pub use crate::cpu_features::CpuFeatureArchitecture;

/// Portable cache and spin hints with checked memory operands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CpuHintPrimitive {
    StoreStreamU8x16,
    StoreStreamF32x8,
    PrefetchReadT0,
    PrefetchReadNta,
    CpuPause,
}

/// Checked unaligned little-endian scalar word load/store primitives in
/// `core/collections/byte_observation.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ByteWordAccessPrimitive {
    LoadU32Le,
    LoadU64Le,
    StoreU32Le,
    StoreU64Le,
}

/// Hardware scalar bit-count and byte-order primitives in `core/numeric/integer.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScalarBitPrimitive {
    TrailingZerosU64,
    TrailingZerosU32,
    LeadingZerosU64,
    LeadingZerosU32,
    SwapBytesU64,
    SwapBytesU32,
}

/// Creates a typed reference at an explicit native trust boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NativeBorrow {
    SharedAt,
    MutableAt,
    SharedSliceAt,
    MutableSliceAt,
    Upgrade,
}

impl NativeBorrow {
    pub const fn is_slice(self) -> bool {
        matches!(self, Self::SharedSliceAt | Self::MutableSliceAt)
    }

    pub const fn is_shared(self) -> bool {
        matches!(self, Self::SharedAt | Self::SharedSliceAt)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ActivationOperation {
    Park,
    Prepare,
    StepFixed,
    StepFixedProgress,
    StepSplit,
    StepSplitProgress,
    Resume,
    ParkShared,
    ParkMutable,
    OpenLease,
    LeaseGet,
    LeaseGetMutable,
    ResumeLease,
}

/// The bounded activation-storage operations of core `activation.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ActivationClaimOperation {
    /// `Activation::try_claim<const Bound: u64>(committed)`.
    TryClaim,
    /// `ActivationClaim::bytes(@mutable claim)`.
    Bytes,
    /// `ActivationClaim::release(claim)`.
    Release,
}

mod packed_integer;
pub use packed_integer::PackedIntegerPrimitive;

/// Generic core collection operation supplied by the compiler.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum CollectionPrimitive {
    Read,
    Borrow,
    BorrowMut,
    Write,
    Range,
    RangeMut,
    ArrayView,
    ArrayViewMut,
    ReadArray,
    BorrowArray,
    BorrowArrayMut,
    WriteArray,
}

/// Splits or merges cells already owned by a live `Run`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RunPartitionOperation {
    Split,
    Merge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RunSliceOperation {
    Shared,
    Mutable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ByteRunOperation {
    InitializeZeroedBytes,
    RetireByteRun,
    RetirePlainRun,
}

/// Core memory single-cell residency, pinned in-place lifecycle, and scoped
/// stack backing primitives in `core/memory/resident.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoreResidentOperation {
    Initialize,
    InitializePinned,
    MoveOut,
    DestroyTake,
    BorrowShared,
    BorrowMut,
    BorrowPinnedMut,
    PinnedAsRef,
    StackBackingOpen,
    StackBackingClose,
    BorrowSlice,
    BorrowSliceMut,
    AdoptZeroed,
    ZeroInitialize,
    RetirePlain,
    Relocate,
}

/// Indexed erased linear custody primitives in `core/memory/each.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum CoreEachOperation {
    EmptyQuantity,
    RetireEmptyQuantity,
    FromOneQuantity,
    IntoOneQuantity,
    SplitQuantity,
    MergeQuantity,
    Empty,
    RetireEmpty,
    FromOne,
    IntoOne,
    Split,
    Merge,
    ShiftLeft,
    ShiftRight,
    BorrowOne,
    BorrowOneMut,
    SparseEmpty,
    SparseRetireEmpty,
    SparseFromOne,
    SparseFromRange,
    SparseIntoRange,
    SparseMerge,
    SparseSplitOne,
    SparseBorrowOne,
    SparseBorrowOneMut,
}

impl CoreEachOperation {
    pub const ALL: [Self; 25] = [
        Self::EmptyQuantity,
        Self::RetireEmptyQuantity,
        Self::FromOneQuantity,
        Self::IntoOneQuantity,
        Self::SplitQuantity,
        Self::MergeQuantity,
        Self::Empty,
        Self::RetireEmpty,
        Self::FromOne,
        Self::IntoOne,
        Self::Split,
        Self::Merge,
        Self::ShiftLeft,
        Self::ShiftRight,
        Self::BorrowOne,
        Self::BorrowOneMut,
        Self::SparseEmpty,
        Self::SparseRetireEmpty,
        Self::SparseFromOne,
        Self::SparseFromRange,
        Self::SparseIntoRange,
        Self::SparseMerge,
        Self::SparseSplitOne,
        Self::SparseBorrowOne,
        Self::SparseBorrowOneMut,
    ];

    pub const fn is_borrow(self) -> bool {
        matches!(
            self,
            Self::BorrowOne | Self::BorrowOneMut | Self::SparseBorrowOne | Self::SparseBorrowOneMut
        )
    }

    pub const fn is_mutable_borrow(self) -> bool {
        matches!(self, Self::BorrowOneMut | Self::SparseBorrowOneMut)
    }

    pub const fn is_merge(self) -> bool {
        matches!(self, Self::MergeQuantity | Self::Merge | Self::SparseMerge)
    }

    pub const fn is_unit_result(self) -> bool {
        matches!(
            self,
            Self::RetireEmptyQuantity | Self::RetireEmpty | Self::SparseRetireEmpty
        )
    }

    pub const fn is_sparse(self) -> bool {
        matches!(
            self,
            Self::SparseEmpty
                | Self::SparseRetireEmpty
                | Self::SparseFromOne
                | Self::SparseFromRange
                | Self::SparseIntoRange
                | Self::SparseMerge
                | Self::SparseSplitOne
                | Self::SparseBorrowOne
                | Self::SparseBorrowOneMut
        )
    }
}

/// Free placed scalar primitives in `layout.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlacedPrimitiveOperation {
    Read,
    Write,
    Take,
    Swap,
}

/// Lifecycle action on an `Access` or `Run` placement profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlacementOperation {
    Initialize,
    MoveOut,
    View,
    Relocate,
}

/// Whether the profile holds a single resident (`Access`) or a run (`Run`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlacementContent {
    Resident,
    Run,
}

/// Hosted operations implemented by the compiler for every hosted target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HostedOperation {
    /// system `Console::write_byte`.
    ConsoleWriteByte,
    /// system `Console::read_byte`.
    ConsoleReadByte,
    /// core `ProcessExit::exit_process`.
    ProcessExit,
}

/// Fixed-image operations implemented by the compiler for `uefi_x86_64`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FixedImageOperation {
    /// core `ProgramStorageEntry::enter`.
    ProgramStorageEntry,
    /// core `ProgramImage::retained_suffix_start`.
    ProgramImageRetainedSuffixStart,
}

impl FixedImageOperation {
    /// Target that provides the fixed-image entry and residency contract.
    pub const TARGET: &'static str = "uefi_x86_64";
}

/// WebAssembly linear-memory and threads operations implemented by the compiler for Wasm targets.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WasmOperation {
    /// core `WasmMemory::grow_pages`.
    MemoryGrow,
    /// core `WasmThreads::wait32`.
    AtomicWait32,
    /// core `WasmThreads::wait64`.
    AtomicWait64,
    /// core `WasmThreads::notify`.
    AtomicNotify,
    /// core `WasmThreads::atomic_wait64`.
    AtomicCellWait64,
    /// core `WasmThreads::atomic_notify`.
    AtomicCellNotify,
}

impl WasmOperation {
    /// Returns true if `target` is a WebAssembly target profile.
    pub fn is_wasm_target(target: &str) -> bool {
        matches!(
            target,
            "wasm32_wasi"
                | "wasm32_freestanding"
                | "wasm32_wasi_p2"
                | "wasm64_wasi"
                | "wasm64_freestanding"
        )
    }
}

/// Target-neutral provider target class for authenticating sealed native
/// intrinsic selections without matching concrete target profile names
/// inside target-neutral Psi semantics.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SealedProviderTargetClass {
    Hosted,
    FixedImage,
    WebAssembly,
}

impl SealedProviderTargetClass {
    /// Classifies a concrete target profile name into its provider target class.
    pub fn for_target_name(target: &str) -> Self {
        if target == FixedImageOperation::TARGET {
            Self::FixedImage
        } else if WasmOperation::is_wasm_target(target) {
            Self::WebAssembly
        } else {
            Self::Hosted
        }
    }
}

/// AlphaBootstrapV5 scalar stream primitives implemented by the compiler for `alpha_bootstrap`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AlphaOperation {
    /// core `AlphaConsoleReadBytePrimitive` (`0x11 READ`).
    ConsoleReadByte,
    /// core `AlphaConsoleWriteBytePrimitive` (`0x12 WRITE`).
    ConsoleWriteByte,
}

impl AlphaOperation {
    /// Target that provides the AlphaBootstrapV5 scalar stream primitives.
    pub const TARGET: &'static str = "alpha_bootstrap";
}

/// Compiler-owned terminal edges of a UEFI x86-64 OS handoff.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UefiHandoffOperation {
    /// Nonreturning jump to the loaded OS entry after Boot Services exit.
    Transfer,
    /// Return to UEFI firmware with an `EFI_STATUS` code.
    FirmwareReturn,
}

impl UefiHandoffOperation {
    /// Target that provides the UEFI OS handoff termination contract.
    pub const TARGET: &'static str = "uefi_x86_64";
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SealedDeclaration {
    /// Exactly this package-relative declaration path.
    Exact(&'static str),
    /// Any single-segment member directly under this owner path.
    MemberOf(&'static str),
}

impl SealedDeclaration {
    pub(crate) fn matches(self, declaration: &str) -> bool {
        match self {
            Self::Exact(path) => declaration == path,
            Self::MemberOf(owner) => crate::RequirementName::parse(declaration)
                .is_some_and(|requirement| requirement.owner == owner),
        }
    }
}

struct SealedIntrinsicRow {
    file: &'static str, // Must match `source.core_relative_path()` (verified in `tests.rs`).
    declaration: SealedDeclaration,
    source: BundledFile,
    intrinsic: SealedIntrinsic,
}

const fn row(
    file: &'static str,
    declaration: &'static str,
    source: BundledFile,
    intrinsic: SealedIntrinsic,
) -> SealedIntrinsicRow {
    SealedIntrinsicRow {
        file,
        declaration: SealedDeclaration::Exact(declaration),
        source,
        intrinsic,
    }
}

const fn member_row(
    file: &'static str,
    owner: &'static str,
    source: BundledFile,
    intrinsic: SealedIntrinsic,
) -> SealedIntrinsicRow {
    SealedIntrinsicRow {
        file,
        declaration: SealedDeclaration::MemberOf(owner),
        source,
        intrinsic,
    }
}

const fn lifecycle(operation: PlacementOperation, content: PlacementContent) -> SealedIntrinsic {
    SealedIntrinsic::PlacementLifecycle { operation, content }
}

const ROWS: &[SealedIntrinsicRow] = &[
    row(
        "proof/equality.omg",
        "Equatable",
        BundledFile::CoreEquality,
        SealedIntrinsic::EqualityProtocol,
    ),
    row(
        "proof/equality.omg",
        "EqualImpliesIdentity",
        BundledFile::CoreEquality,
        SealedIntrinsic::EqualityEvidence,
    ),
    row(
        "proof/equality.omg",
        "IdentityImpliesEqual",
        BundledFile::CoreEquality,
        SealedIntrinsic::EqualityEvidence,
    ),
    row(
        "memory/unsafe.omg",
        "borrow_at",
        BundledFile::CoreUnsafe,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NativeBorrow(NativeBorrow::SharedAt)),
    ),
    row(
        "memory/unsafe.omg",
        "borrow_mutable_at",
        BundledFile::CoreUnsafe,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NativeBorrow(
            NativeBorrow::MutableAt,
        )),
    ),
    row(
        "memory/unsafe.omg",
        "borrow_slice_at",
        BundledFile::CoreUnsafe,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NativeBorrow(
            NativeBorrow::SharedSliceAt,
        )),
    ),
    row(
        "memory/unsafe.omg",
        "borrow_slice_mut_at",
        BundledFile::CoreUnsafe,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NativeBorrow(
            NativeBorrow::MutableSliceAt,
        )),
    ),
    row(
        "memory/unsafe.omg",
        "upgrade_mutability",
        BundledFile::CoreUnsafe,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NativeBorrow(NativeBorrow::Upgrade)),
    ),
    row(
        "collections/indexing.omg",
        "read",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::Read,
        )),
    ),
    row(
        "collections/indexing.omg",
        "borrow",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::Borrow,
        )),
    ),
    row(
        "collections/indexing.omg",
        "borrow_mut",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::BorrowMut,
        )),
    ),
    row(
        "collections/indexing.omg",
        "write",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::Write,
        )),
    ),
    row(
        "collections/indexing.omg",
        "range",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::Range,
        )),
    ),
    row(
        "collections/indexing.omg",
        "range_mut",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::RangeMut,
        )),
    ),
    row(
        "collections/indexing.omg",
        "view",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::ArrayView,
        )),
    ),
    row(
        "collections/indexing.omg",
        "view_mut",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::ArrayViewMut,
        )),
    ),
    row(
        "collections/indexing.omg",
        "read_array",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::ReadArray,
        )),
    ),
    row(
        "collections/indexing.omg",
        "borrow_array",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::BorrowArray,
        )),
    ),
    row(
        "collections/indexing.omg",
        "borrow_array_mut",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::BorrowArrayMut,
        )),
    ),
    row(
        "collections/indexing.omg",
        "write_array",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::WriteArray,
        )),
    ),
    row(
        "concurrency/atomic.omg",
        "fence",
        BundledFile::CoreAtomic,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::AtomicFence),
    ),
    row(
        "hardware/cache_memory.omg",
        "store_stream_u8x16",
        BundledFile::CoreCacheMemory,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuHint(
            CpuHintPrimitive::StoreStreamU8x16,
        )),
    ),
    row(
        "hardware/x86_64.omg",
        "cpu_supports",
        BundledFile::CoreX86_64,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuSupports(
            CpuFeatureArchitecture::X86_64,
        )),
    ),
    row(
        "hardware/aarch64.omg",
        "cpu_supports",
        BundledFile::CoreAarch64,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuSupports(
            CpuFeatureArchitecture::Aarch64,
        )),
    ),
    row(
        "hardware/cache_memory.omg",
        "store_stream_f32x8",
        BundledFile::CoreCacheMemory,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuHint(
            CpuHintPrimitive::StoreStreamF32x8,
        )),
    ),
    row(
        "hardware/cache_memory.omg",
        "prefetch_read_t0",
        BundledFile::CoreCacheMemory,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuHint(
            CpuHintPrimitive::PrefetchReadT0,
        )),
    ),
    row(
        "hardware/cache_memory.omg",
        "prefetch_read_nta",
        BundledFile::CoreCacheMemory,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuHint(
            CpuHintPrimitive::PrefetchReadNta,
        )),
    ),
    row(
        "hardware/cache_memory.omg",
        "cpu_pause",
        BundledFile::CoreCacheMemory,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuHint(CpuHintPrimitive::CpuPause)),
    ),
    row(
        "numeric/integer.omg",
        "trailing_zeros_u64",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::TrailingZerosU64,
        )),
    ),
    row(
        "numeric/integer.omg",
        "trailing_zeros_u32",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::TrailingZerosU32,
        )),
    ),
    row(
        "numeric/integer.omg",
        "leading_zeros_u64",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::LeadingZerosU64,
        )),
    ),
    row(
        "numeric/integer.omg",
        "leading_zeros_u32",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::LeadingZerosU32,
        )),
    ),
    row(
        "numeric/integer.omg",
        "swap_bytes_u64",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::SwapBytesU64,
        )),
    ),
    row(
        "numeric/integer.omg",
        "swap_bytes_u32",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::SwapBytesU32,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "valid_utf8",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteObservation(
            ByteSequencePredicate::ValidUtf8,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "no_nul",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteObservation(
            ByteSequencePredicate::NoNul,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "ascii_only",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteObservation(
            ByteSequencePredicate::AsciiOnly,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "non_empty",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteObservation(
            ByteSequencePredicate::NonEmpty,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "load_u32_le",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteWordAccess(
            ByteWordAccessPrimitive::LoadU32Le,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "load_u64_le",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteWordAccess(
            ByteWordAccessPrimitive::LoadU64Le,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "store_u32_le",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteWordAccess(
            ByteWordAccessPrimitive::StoreU32Le,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "store_u64_le",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteWordAccess(
            ByteWordAccessPrimitive::StoreU64Le,
        )),
    ),
    row(
        "float/float_operations.omg",
        "Float::meaning32",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::FloatProjection),
    ),
    row(
        "float/float_operations.omg",
        "Float::meaning64",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::FloatProjection),
    ),
    member_row(
        "float/float_operations.omg",
        "FloatSemantics",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::FloatSemantics),
    ),
    row(
        "math/nat.omg",
        "Nat::Descending",
        BundledFile::CoreNat,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NaturalRanking),
    ),
    row(
        "math/nat.omg",
        "Nat::BoundedDistance",
        BundledFile::CoreNat,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NaturalRanking),
    ),
    row(
        "math/nat.omg",
        "Nat::IncreasingTo",
        BundledFile::CoreNat,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NaturalRanking),
    ),
    member_row(
        "float/float_operations.omg",
        "Float",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "F32",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "F64",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "I8",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "I16",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "I32",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "I64",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "U8",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "U16",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "U32",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "U64",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    row(
        "memory/layout.omg",
        "LayoutTarget",
        BundledFile::CoreLayout,
        SealedIntrinsic::LayoutTargetData,
    ),
    row(
        "memory/layout.omg",
        "LayoutStorage",
        BundledFile::CoreLayout,
        SealedIntrinsic::LayoutStorageData,
    ),
    row(
        "memory/layout.omg",
        "layout_target_facts",
        BundledFile::CoreLayout,
        SealedIntrinsic::LayoutTargetFacts,
    ),
    row(
        "memory/layout.omg",
        "layout_plan_place_private",
        BundledFile::CoreLayout,
        SealedIntrinsic::PrivateLayoutPlacement,
    ),
    row(
        "memory/layout.omg",
        "layout_plan_place_private_field",
        BundledFile::CoreLayout,
        SealedIntrinsic::PrivateLayoutPlacement,
    ),
    row(
        "memory/layout.omg",
        "read",
        BundledFile::CoreLayout,
        SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Read),
    ),
    row(
        "memory/layout.omg",
        "write",
        BundledFile::CoreLayout,
        SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Write),
    ),
    row(
        "memory/layout.omg",
        "take",
        BundledFile::CoreLayout,
        SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Take),
    ),
    row(
        "memory/layout.omg",
        "swap",
        BundledFile::CoreLayout,
        SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Swap),
    ),
    row(
        "memory/access.omg",
        "view",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::View, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "view_mut",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::View, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "view_resident_mut",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::View, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "initialize_from_profile",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::Initialize, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "extract_resident",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::MoveOut, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "view_backing_from_profile",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::View, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "view_backing_mut_from_profile",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::View, PlacementContent::Resident),
    ),
    row(
        "memory/run.omg",
        "retire_empty",
        BundledFile::CoreRun,
        SealedIntrinsic::EmptyRunRelease,
    ),
    row(
        "memory/run.omg",
        "split",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::RunPartition(
            RunPartitionOperation::Split,
        )),
    ),
    row(
        "memory/run.omg",
        "merge",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::RunPartition(
            RunPartitionOperation::Merge,
        )),
    ),
    row(
        "memory/run.omg",
        "Run::as_slice",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::RunSlice(RunSliceOperation::Shared)),
    ),
    row(
        "memory/run.omg",
        "Run::as_mut_slice",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::RunSlice(RunSliceOperation::Mutable)),
    ),
    row(
        "memory/run.omg",
        "Run::initialize_zeroed_bytes",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteRun(
            ByteRunOperation::InitializeZeroedBytes,
        )),
    ),
    row(
        "memory/run.omg",
        "Run::initialize_zeroed",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ZeroedRun),
    ),
    row(
        "memory/run.omg",
        "Run::retire_byte_run",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteRun(
            ByteRunOperation::RetireByteRun,
        )),
    ),
    row(
        "memory/run.omg",
        "Run::retire_plain",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteRun(
            ByteRunOperation::RetirePlainRun,
        )),
    ),
    row(
        "memory/resident.omg",
        "initialize",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::Initialize,
        )),
    ),
    row(
        "memory/resident.omg",
        "initialize_in",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::Initialize,
        )),
    ),
    row(
        "memory/resident.omg",
        "initialize_in_place_raw",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::InitializePinned,
        )),
    ),
    row(
        "memory/resident.omg",
        "initialize_in_place_in_raw",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::InitializePinned,
        )),
    ),
    row(
        "memory/resident.omg",
        "move_out",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::MoveOut,
        )),
    ),
    row(
        "memory/resident.omg",
        "move_out_in",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::MoveOut,
        )),
    ),
    row(
        "memory/resident.omg",
        "destroy_take_raw",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::DestroyTake,
        )),
    ),
    row(
        "memory/resident.omg",
        "destroy_take_in_raw",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::DestroyTake,
        )),
    ),
    row(
        "memory/resident.omg",
        "borrow_resident",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::BorrowShared,
        )),
    ),
    row(
        "memory/resident.omg",
        "borrow_resident_in",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::BorrowShared,
        )),
    ),
    row(
        "memory/resident.omg",
        "borrow_resident_mut",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::BorrowMut,
        )),
    ),
    row(
        "memory/resident.omg",
        "borrow_resident_mut_in",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::BorrowMut,
        )),
    ),
    row(
        "memory/resident.omg",
        "borrow_pinned_mut",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::BorrowPinnedMut,
        )),
    ),
    row(
        "memory/resident.omg",
        "borrow_pinned_mut_in",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::BorrowPinnedMut,
        )),
    ),
    row(
        "memory/resident.omg",
        "pinned_as_ref",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::PinnedAsRef,
        )),
    ),
    row(
        "memory/resident.omg",
        "pinned_field_mut",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResidentPinnedFieldMut),
    ),
    row(
        "memory/resident.omg",
        "stack_backing_open",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::StackBackingOpen,
        )),
    ),
    row(
        "memory/resident.omg",
        "stack_backing_close",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::StackBackingClose,
        )),
    ),
    row(
        "memory/resident.omg",
        "borrow_slice",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::BorrowSlice,
        )),
    ),
    row(
        "memory/resident.omg",
        "borrow_slice_in",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::BorrowSlice,
        )),
    ),
    row(
        "memory/resident.omg",
        "borrow_slice_mut",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::BorrowSliceMut,
        )),
    ),
    row(
        "memory/resident.omg",
        "borrow_slice_mut_in",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::BorrowSliceMut,
        )),
    ),
    row(
        "memory/resident.omg",
        "adopt_zeroed",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::AdoptZeroed,
        )),
    ),
    row(
        "memory/resident.omg",
        "zero_initialize",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::ZeroInitialize,
        )),
    ),
    row(
        "memory/resident.omg",
        "zero_initialize_in",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::ZeroInitialize,
        )),
    ),
    row(
        "memory/resident.omg",
        "retire_plain",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::RetirePlain,
        )),
    ),
    row(
        "memory/resident.omg",
        "relocate",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::Relocate,
        )),
    ),
    row(
        "memory/resident.omg",
        "relocate_in",
        BundledFile::CoreResident,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreResident(
            CoreResidentOperation::Relocate,
        )),
    ),
    row(
        "memory/each.omg",
        "empty_quantity",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::EmptyQuantity,
        )),
    ),
    row(
        "memory/each.omg",
        "retire_empty_quantity",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::RetireEmptyQuantity,
        )),
    ),
    row(
        "memory/each.omg",
        "from_one_quantity",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::FromOneQuantity,
        )),
    ),
    row(
        "memory/each.omg",
        "into_one_quantity",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::IntoOneQuantity,
        )),
    ),
    row(
        "memory/each.omg",
        "split_quantity",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SplitQuantity,
        )),
    ),
    row(
        "memory/each.omg",
        "merge_quantity",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::MergeQuantity,
        )),
    ),
    row(
        "memory/each.omg",
        "empty",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(CoreEachOperation::Empty)),
    ),
    row(
        "memory/each.omg",
        "retire_empty",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::RetireEmpty,
        )),
    ),
    row(
        "memory/each.omg",
        "from_one",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(CoreEachOperation::FromOne)),
    ),
    row(
        "memory/each.omg",
        "into_one",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(CoreEachOperation::IntoOne)),
    ),
    row(
        "memory/each.omg",
        "split",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(CoreEachOperation::Split)),
    ),
    row(
        "memory/each.omg",
        "merge",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(CoreEachOperation::Merge)),
    ),
    row(
        "memory/each.omg",
        "shift_left",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::ShiftLeft,
        )),
    ),
    row(
        "memory/each.omg",
        "shift_right",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::ShiftRight,
        )),
    ),
    row(
        "memory/each.omg",
        "borrow_one",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::BorrowOne,
        )),
    ),
    row(
        "memory/each.omg",
        "borrow_one_mut",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::BorrowOneMut,
        )),
    ),
    row(
        "memory/each.omg",
        "empty_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(CoreEachOperation::Empty)),
    ),
    row(
        "memory/each.omg",
        "retire_empty_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::RetireEmpty,
        )),
    ),
    row(
        "memory/each.omg",
        "from_one_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(CoreEachOperation::FromOne)),
    ),
    row(
        "memory/each.omg",
        "into_one_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(CoreEachOperation::IntoOne)),
    ),
    row(
        "memory/each.omg",
        "split_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(CoreEachOperation::Split)),
    ),
    row(
        "memory/each.omg",
        "merge_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(CoreEachOperation::Merge)),
    ),
    row(
        "memory/each.omg",
        "shift_left_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::ShiftLeft,
        )),
    ),
    row(
        "memory/each.omg",
        "shift_right_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::ShiftRight,
        )),
    ),
    row(
        "memory/each.omg",
        "borrow_one_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::BorrowOne,
        )),
    ),
    row(
        "memory/each.omg",
        "borrow_one_mut_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::BorrowOneMut,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_empty",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseEmpty,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_retire_empty",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseRetireEmpty,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_from_one",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseFromOne,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_from_range",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseFromRange,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_into_range",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseIntoRange,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_merge",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseMerge,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_split_one",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseSplitOne,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_borrow_one",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseBorrowOne,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_borrow_one_mut",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseBorrowOneMut,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_empty_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseEmpty,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_retire_empty_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseRetireEmpty,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_from_one_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseFromOne,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_from_range_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseFromRange,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_into_range_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseIntoRange,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_merge_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseMerge,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_split_one_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseSplitOne,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_borrow_one_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseBorrowOne,
        )),
    ),
    row(
        "memory/each.omg",
        "sparse_borrow_one_mut_at",
        BundledFile::CoreEach,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CoreEach(
            CoreEachOperation::SparseBorrowOneMut,
        )),
    ),
    row(
        "memory/run.omg",
        "Run::initialize_from_profile",
        BundledFile::CoreRun,
        lifecycle(PlacementOperation::Initialize, PlacementContent::Run),
    ),
    row(
        "memory/run.omg",
        "Run::extract_from_profile",
        BundledFile::CoreRun,
        lifecycle(PlacementOperation::MoveOut, PlacementContent::Run),
    ),
    row(
        "memory/run.omg",
        "Run::relocate_from_profiles",
        BundledFile::CoreRun,
        lifecycle(PlacementOperation::Relocate, PlacementContent::Run),
    ),
    row(
        "memory/layout.omg",
        "Accessor",
        BundledFile::CoreLayout,
        SealedIntrinsic::PlacedAccessorTemplate,
    ),
    row(
        "process/process_exit_native.omg",
        "ProcessExitPrimitive",
        BundledFile::CoreProcessExitNative,
        SealedIntrinsic::HostedPrimitive(HostedOperation::ProcessExit),
    ),
    row(
        "process/process_exit.omg",
        "ProcessExit::exit_process",
        BundledFile::CoreProcessExit,
        SealedIntrinsic::HostedRequirement(HostedOperation::ProcessExit),
    ),
    row(
        "memory/extent.omg",
        "ProgramStorageEntry::enter",
        BundledFile::CoreExtent,
        SealedIntrinsic::FixedImageRequirement(FixedImageOperation::ProgramStorageEntry),
    ),
    row(
        "memory/extent.omg",
        "ProgramStorageEntryNativeProvider::ProgramStorageEntry::enter",
        BundledFile::CoreExtent,
        SealedIntrinsic::FixedImageRealization(FixedImageOperation::ProgramStorageEntry),
    ),
    row(
        "process/program_image.omg",
        "ProgramImage::retained_suffix_start",
        BundledFile::CoreProgramImage,
        SealedIntrinsic::FixedImageRequirement(
            FixedImageOperation::ProgramImageRetainedSuffixStart,
        ),
    ),
    row(
        "process/program_image.omg",
        "ProgramImageNativeProvider::ProgramImage::retained_suffix_start",
        BundledFile::CoreProgramImage,
        SealedIntrinsic::FixedImageRealization(
            FixedImageOperation::ProgramImageRetainedSuffixStart,
        ),
    ),
    row(
        "wasm_primitives.omg",
        "WasmMemory::grow_pages",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::MemoryGrow),
    ),
    row(
        "wasm_primitives.omg",
        "WasmMemoryNativeProvider::WasmMemory::grow_pages",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::MemoryGrow),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreads::wait32",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::AtomicWait32),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreadsNativeProvider::WasmThreads::wait32",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::AtomicWait32),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreads::wait64",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::AtomicWait64),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreadsNativeProvider::WasmThreads::wait64",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::AtomicWait64),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreads::notify",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::AtomicNotify),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreadsNativeProvider::WasmThreads::notify",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::AtomicNotify),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreads::atomic_wait64",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::AtomicCellWait64),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreadsNativeProvider::WasmThreads::atomic_wait64",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::AtomicCellWait64),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreads::atomic_notify",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::AtomicCellNotify),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreadsNativeProvider::WasmThreads::atomic_notify",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::AtomicCellNotify),
    ),
    row(
        "alpha_primitives.omg",
        "AlphaConsoleReadBytePrimitive",
        BundledFile::CoreAlphaPrimitives,
        SealedIntrinsic::AlphaPrimitive(AlphaOperation::ConsoleReadByte),
    ),
    row(
        "alpha_primitives.omg",
        "AlphaConsoleWriteBytePrimitive",
        BundledFile::CoreAlphaPrimitives,
        SealedIntrinsic::AlphaPrimitive(AlphaOperation::ConsoleWriteByte),
    ),
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("X86StaticInterruptScope::run"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Install),
    },
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("X86StaticInterruptScope::run_with_state"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Install),
    },
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("view_static_interrupt_context"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Context),
    },
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("begin_static_interrupt_completion"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::BeginCompletion),
    },
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("finish_static_interrupt_completion"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::FinishCompletion),
    },
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("view_static_interrupt_arrival_frame"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::ArrivalFrame),
    },
    row(
        "concurrency/activation.omg",
        "Activation::try_claim",
        BundledFile::CoreActivation,
        SealedIntrinsic::ActivationClaim(ActivationClaimOperation::TryClaim),
    ),
    row(
        "concurrency/activation.omg",
        "ActivationClaim::bytes",
        BundledFile::CoreActivation,
        SealedIntrinsic::ActivationClaim(ActivationClaimOperation::Bytes),
    ),
    row(
        "concurrency/activation.omg",
        "ActivationClaim::release",
        BundledFile::CoreActivation,
        SealedIntrinsic::ActivationClaim(ActivationClaimOperation::Release),
    ),
    row(
        "concurrency/activation.omg",
        "ActivationClaim",
        BundledFile::CoreActivation,
        SealedIntrinsic::ActivationClaimData,
    ),
    row(
        "concurrency/activation.omg",
        "park",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::Park),
    ),
    row(
        "concurrency/activation.omg",
        "prepare",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::Prepare),
    ),
    row(
        "concurrency/activation.omg",
        "step_fixed",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::StepFixed),
    ),
    row(
        "concurrency/activation.omg",
        "step_fixed_progress",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::StepFixedProgress),
    ),
    row(
        "concurrency/activation.omg",
        "step_split",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::StepSplit),
    ),
    row(
        "concurrency/activation.omg",
        "step_split_progress",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::StepSplitProgress),
    ),
    row(
        "concurrency/activation.omg",
        "resume",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::Resume),
    ),
    row(
        "concurrency/activation.omg",
        "park_shared",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::ParkShared),
    ),
    row(
        "concurrency/activation.omg",
        "park_mutable",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::ParkMutable),
    ),
    row(
        "concurrency/activation.omg",
        "open_lease",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::OpenLease),
    ),
    row(
        "concurrency/activation.omg",
        "lease_get",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::LeaseGet),
    ),
    row(
        "concurrency/activation.omg",
        "lease_get_mutable",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::LeaseGetMutable),
    ),
    row(
        "concurrency/activation.omg",
        "resume_lease",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::ResumeLease),
    ),
    row(
        "types/provider.omg",
        "Provider",
        BundledFile::CoreProvider,
        SealedIntrinsic::OwnedProviderData,
    ),
    SealedIntrinsicRow {
        file: "concurrency/task.omg",
        declaration: SealedDeclaration::Exact("TaskRuntime::start"),
        source: BundledFile::CoreTask,
        intrinsic: SealedIntrinsic::TaskRuntimeStart,
    },
    SealedIntrinsicRow {
        file: "concurrency/task.omg",
        declaration: SealedDeclaration::Exact("TaskRuntime::try_start"),
        source: BundledFile::CoreTask,
        intrinsic: SealedIntrinsic::TaskRuntimeTryStart,
    },
    row(
        "process/uefi_handoff_termination.omg",
        "UefiOsHandoffTermination::transfer",
        BundledFile::CoreUefiHandoffTermination,
        SealedIntrinsic::UefiHandoffTermination(UefiHandoffOperation::Transfer),
    ),
    row(
        "process/uefi_handoff_termination.omg",
        "UefiOsHandoffTermination::firmware_return",
        BundledFile::CoreUefiHandoffTermination,
        SealedIntrinsic::UefiHandoffTermination(UefiHandoffOperation::FirmwareReturn),
    ),
];

/// Location of a declaration known to the catalog.
pub struct BundledDeclaration {
    pub file: &'static Path,       // Package-relative path under `core/`.
    pub declaration: &'static str, // Exact package-relative declaration path inside `file`.
    pub source: BundledFile,
}

pub struct SealedIntrinsicCatalog;

impl SealedIntrinsicCatalog {
    /// Returns the single exact declaration for `intrinsic`, or `None` for
    /// member-family entries.
    pub fn exact_declaration(intrinsic: SealedIntrinsic) -> Option<BundledDeclaration> {
        if let SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(primitive)) =
            intrinsic
        {
            return Some(BundledDeclaration {
                file: Path::new("hardware/assembly_packed_integer.omg"),
                declaration: primitive.mnemonic(),
                source: BundledFile::CoreAssemblyPackedInteger,
            });
        }
        let mut matches = ROWS.iter().filter(|row| row.intrinsic == intrinsic);
        let (Some(row), None) = (matches.next(), matches.next()) else {
            return None;
        };
        let SealedDeclaration::Exact(declaration) = row.declaration else {
            return None;
        };
        Some(BundledDeclaration {
            file: Path::new(row.file),
            declaration,
            source: row.source,
        })
    }

    /// Returns the sealed intrinsic matching `file`, `declaration`, and `matches_source`.
    pub fn match_declaration(
        file: &Path,
        declaration: &str,
        matches_source: impl Fn(BundledFile) -> bool,
    ) -> Option<SealedIntrinsic> {
        let bundled = BundledFile::from_core_relative_path(file)?;
        let intrinsic = Self::classify_bundled(bundled, declaration)?;
        matches_source(bundled).then_some(intrinsic)
    }

    /// Returns the intrinsic for an already verified bundled core file and declaration.
    pub fn classify_bundled(file: BundledFile, declaration: &str) -> Option<SealedIntrinsic> {
        if file == BundledFile::CoreAssemblyPackedInteger
            && let Some(primitive) = PackedIntegerPrimitive::from_mnemonic(declaration)
        {
            return Some(SealedIntrinsic::CompilerPrimitive(
                CompilerPrimitive::PackedInteger(primitive),
            ));
        }
        ROWS.iter()
            .find(|row| row.source == file && row.declaration.matches(declaration))
            .map(|row| row.intrinsic)
    }
}

#[cfg(test)]
mod tests;
