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
// `PackedIntegerPrimitive` in `packed_integer.rs`.

// Scope boundary: matching a row grants identity only; each consumer still
// authenticates the declaration's signature, supply mode, and contracts before
// realizing the operation. Bundled declarations that need identity recognition
// without compiler custody belong in `core_vocabulary`, not here.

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
    /// Core identity body that also records a private-slot placement.
    PrivateLayoutPlacement,
    /// Free placed `read`/`write`/`take`/`swap` primitive in `layout.omg`.
    PlacedPrimitive(PlacedPrimitiveOperation),
    /// Sealed placement-lifecycle operation on a backed range profile.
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
                | Self::StaticInterrupt(_)
                | Self::CompilerPrimitive(
                    CompilerPrimitive::CoreResident(_)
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
    CoreResident(CoreResidentOperation),
    CoreResidentPinnedFieldMut,
    CoreEach(CoreEachOperation),
    NativeBorrow(NativeBorrow),
    ScalarBit(ScalarBitPrimitive),
    ByteWordAccess(ByteWordAccessPrimitive),
    CpuHint(CpuHintPrimitive),
    CpuSupports(CpuFeatureArchitecture),
    Secret(SecretPrimitive),
}

/// Compiler-supplied secret scalar operations in `core/secret.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SecretPrimitive {
    Select,
    Declassify,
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
    CountOnesU64,
    CountOnesU32,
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

/// Lifecycle action on an `Access` placement profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlacementOperation {
    View,
}

/// Content shape held by an `Access` placement profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlacementContent {
    Resident,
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

const fn lifecycle(operation: PlacementOperation, content: PlacementContent) -> SealedIntrinsic {
    SealedIntrinsic::PlacementLifecycle { operation, content }
}

// Both catalogs group declarations by file and expand them into flat slices.
// Each keeps its own row type and the original order for first-match lookup.
macro_rules! bundled_declarations {
    ($row:ident, $field:ident; $($source:ident($file:literal) {
        $($declaration:expr => $value:expr,)+
    })+) => {
        &[$($(
            $row {
                file: $file,
                source: $crate::bundled_files::BundledFile::$source,
                declaration: $declaration,
                $field: $value,
            },
        )+)+]
    };
}
pub(crate) use bundled_declarations;

// Specific declarations such as Float::meaning32 precede the Float member family.
const ROWS: &[SealedIntrinsicRow] = {
    use CompilerPrimitive::{
        AtomicFence, ByteObservation, ByteWordAccess, Collection, CoreEach, CoreResident,
        CoreResidentPinnedFieldMut, CpuHint, CpuSupports, FloatProjection, FloatSemantics,
        NaturalRanking, ScalarBit,
    };
    use FixedImageOperation::ProgramImageRetainedSuffixStart;
    use SealedDeclaration::{Exact, MemberOf};
    use SealedIntrinsic::CompilerPrimitive as Primitive;

    bundled_declarations! {
        SealedIntrinsicRow, intrinsic;
        CoreEquality("proof/equality.omg") {
            Exact("Equatable") => SealedIntrinsic::EqualityProtocol,
            Exact("EqualImpliesIdentity") => SealedIntrinsic::EqualityEvidence,
            Exact("IdentityImpliesEqual") => SealedIntrinsic::EqualityEvidence,
        }
        CoreUnsafe("memory/unsafe.omg") {
            Exact("borrow_at") =>
                Primitive(CompilerPrimitive::NativeBorrow(NativeBorrow::SharedAt)),
            Exact("borrow_mutable_at") =>
                Primitive(CompilerPrimitive::NativeBorrow(NativeBorrow::MutableAt)),
            Exact("borrow_slice_at") =>
                Primitive(CompilerPrimitive::NativeBorrow(NativeBorrow::SharedSliceAt)),
            Exact("borrow_slice_mut_at") =>
                Primitive(CompilerPrimitive::NativeBorrow(NativeBorrow::MutableSliceAt)),
            Exact("upgrade_mutability") =>
                Primitive(CompilerPrimitive::NativeBorrow(NativeBorrow::Upgrade)),
        }
        CoreIndexing("collections/indexing.omg") {
            Exact("read") => Primitive(Collection(CollectionPrimitive::Read)),
            Exact("borrow") => Primitive(Collection(CollectionPrimitive::Borrow)),
            Exact("borrow_mut") => Primitive(Collection(CollectionPrimitive::BorrowMut)),
            Exact("write") => Primitive(Collection(CollectionPrimitive::Write)),
            Exact("range") => Primitive(Collection(CollectionPrimitive::Range)),
            Exact("range_mut") => Primitive(Collection(CollectionPrimitive::RangeMut)),
            Exact("view") => Primitive(Collection(CollectionPrimitive::ArrayView)),
            Exact("view_mut") => Primitive(Collection(CollectionPrimitive::ArrayViewMut)),
            Exact("read_array") => Primitive(Collection(CollectionPrimitive::ReadArray)),
            Exact("borrow_array") => Primitive(Collection(CollectionPrimitive::BorrowArray)),
            Exact("borrow_array_mut") => Primitive(Collection(CollectionPrimitive::BorrowArrayMut)),
            Exact("write_array") => Primitive(Collection(CollectionPrimitive::WriteArray)),
        }
        CoreAtomic("concurrency/atomic.omg") {
            Exact("fence") => Primitive(AtomicFence),
            Exact("interruption_fence") => Primitive(AtomicFence),
        }
        CoreCacheMemory("hardware/cache_memory.omg") {
            Exact("store_stream_u8x16") => Primitive(CpuHint(CpuHintPrimitive::StoreStreamU8x16)),
        }
        CoreX86_64("hardware/x86_64.omg") {
            Exact("cpu_supports") => Primitive(CpuSupports(CpuFeatureArchitecture::X86_64)),
        }
        CoreAarch64("hardware/aarch64.omg") {
            Exact("cpu_supports") => Primitive(CpuSupports(CpuFeatureArchitecture::Aarch64)),
        }
        CoreCacheMemory("hardware/cache_memory.omg") {
            Exact("store_stream_f32x8") => Primitive(CpuHint(CpuHintPrimitive::StoreStreamF32x8)),
            Exact("prefetch_read_t0") => Primitive(CpuHint(CpuHintPrimitive::PrefetchReadT0)),
            Exact("prefetch_read_nta") => Primitive(CpuHint(CpuHintPrimitive::PrefetchReadNta)),
            Exact("cpu_pause") => Primitive(CpuHint(CpuHintPrimitive::CpuPause)),
        }
        CoreInteger("numeric/integer.omg") {
            Exact("trailing_zeros_u64") =>
                Primitive(ScalarBit(ScalarBitPrimitive::TrailingZerosU64)),
            Exact("trailing_zeros_u32") =>
                Primitive(ScalarBit(ScalarBitPrimitive::TrailingZerosU32)),
            Exact("leading_zeros_u64") => Primitive(ScalarBit(ScalarBitPrimitive::LeadingZerosU64)),
            Exact("leading_zeros_u32") => Primitive(ScalarBit(ScalarBitPrimitive::LeadingZerosU32)),
            Exact("swap_bytes_u64") => Primitive(ScalarBit(ScalarBitPrimitive::SwapBytesU64)),
            Exact("swap_bytes_u32") => Primitive(ScalarBit(ScalarBitPrimitive::SwapBytesU32)),
            Exact("count_ones_u64") => Primitive(ScalarBit(ScalarBitPrimitive::CountOnesU64)),
            Exact("count_ones_u32") => Primitive(ScalarBit(ScalarBitPrimitive::CountOnesU32)),
        }
        CoreByteObservation("collections/byte_observation.omg") {
            Exact("valid_utf8") => Primitive(ByteObservation(ByteSequencePredicate::ValidUtf8)),
            Exact("no_nul") => Primitive(ByteObservation(ByteSequencePredicate::NoNul)),
            Exact("ascii_only") => Primitive(ByteObservation(ByteSequencePredicate::AsciiOnly)),
            Exact("non_empty") => Primitive(ByteObservation(ByteSequencePredicate::NonEmpty)),
            Exact("load_u32_le") => Primitive(ByteWordAccess(ByteWordAccessPrimitive::LoadU32Le)),
            Exact("load_u64_le") => Primitive(ByteWordAccess(ByteWordAccessPrimitive::LoadU64Le)),
            Exact("store_u32_le") => Primitive(ByteWordAccess(ByteWordAccessPrimitive::StoreU32Le)),
            Exact("store_u64_le") => Primitive(ByteWordAccess(ByteWordAccessPrimitive::StoreU64Le)),
        }
        CoreFloatOperations("float/float_operations.omg") {
            Exact("Float::meaning32") => Primitive(FloatProjection),
            Exact("Float::meaning64") => Primitive(FloatProjection),
            MemberOf("FloatSemantics") => Primitive(FloatSemantics),
        }
        CoreNat("math/nat.omg") {
            Exact("Nat::Descending") => Primitive(NaturalRanking),
            Exact("Nat::BoundedDistance") => Primitive(NaturalRanking),
            Exact("Nat::IncreasingTo") => Primitive(NaturalRanking),
        }
        CoreFloatOperations("float/float_operations.omg") {
            MemberOf("Float") => SealedIntrinsic::FloatOperationRequirement,
            MemberOf("F32") => SealedIntrinsic::FloatOperationRequirement,
            MemberOf("F64") => SealedIntrinsic::FloatOperationRequirement,
            MemberOf("I8") => SealedIntrinsic::FloatOperationRequirement,
            MemberOf("I16") => SealedIntrinsic::FloatOperationRequirement,
            MemberOf("I32") => SealedIntrinsic::FloatOperationRequirement,
            MemberOf("I64") => SealedIntrinsic::FloatOperationRequirement,
            MemberOf("U8") => SealedIntrinsic::FloatOperationRequirement,
            MemberOf("U16") => SealedIntrinsic::FloatOperationRequirement,
            MemberOf("U32") => SealedIntrinsic::FloatOperationRequirement,
            MemberOf("U64") => SealedIntrinsic::FloatOperationRequirement,
        }
        CoreLayout("memory/layout.omg") {
            Exact("LayoutTarget") => SealedIntrinsic::LayoutTargetData,
            Exact("LayoutStorage") => SealedIntrinsic::LayoutStorageData,
            Exact("layout_target_facts") => SealedIntrinsic::LayoutTargetFacts,
            Exact("layout_plan_place_private") => SealedIntrinsic::PrivateLayoutPlacement,
            Exact("layout_plan_place_private_field") => SealedIntrinsic::PrivateLayoutPlacement,
            Exact("read") => SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Read),
            Exact("write") => SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Write),
            Exact("take") => SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Take),
            Exact("swap") => SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Swap),
        }
        CoreAccess("memory/access.omg") {
            Exact("view") => lifecycle(PlacementOperation::View, PlacementContent::Resident),
            Exact("view_mut") => lifecycle(PlacementOperation::View, PlacementContent::Resident),
            Exact("view_backing_from_profile") =>
                lifecycle(PlacementOperation::View, PlacementContent::Resident),
            Exact("view_backing_mut_from_profile") =>
                lifecycle(PlacementOperation::View, PlacementContent::Resident),
        }
        CoreResident("memory/resident.omg") {
            Exact("initialize") => Primitive(CoreResident(CoreResidentOperation::Initialize)),
            Exact("initialize_in") => Primitive(CoreResident(CoreResidentOperation::Initialize)),
            Exact("initialize_in_place_raw") =>
                Primitive(CoreResident(CoreResidentOperation::InitializePinned)),
            Exact("initialize_in_place_in_raw") =>
                Primitive(CoreResident(CoreResidentOperation::InitializePinned)),
            Exact("move_out") => Primitive(CoreResident(CoreResidentOperation::MoveOut)),
            Exact("move_out_in") => Primitive(CoreResident(CoreResidentOperation::MoveOut)),
            Exact("destroy_take_raw") =>
                Primitive(CoreResident(CoreResidentOperation::DestroyTake)),
            Exact("destroy_take_in_raw") =>
                Primitive(CoreResident(CoreResidentOperation::DestroyTake)),
            Exact("borrow_resident") =>
                Primitive(CoreResident(CoreResidentOperation::BorrowShared)),
            Exact("borrow_resident_in") =>
                Primitive(CoreResident(CoreResidentOperation::BorrowShared)),
            Exact("borrow_resident_mut") =>
                Primitive(CoreResident(CoreResidentOperation::BorrowMut)),
            Exact("borrow_resident_mut_in") =>
                Primitive(CoreResident(CoreResidentOperation::BorrowMut)),
            Exact("borrow_pinned_mut") =>
                Primitive(CoreResident(CoreResidentOperation::BorrowPinnedMut)),
            Exact("borrow_pinned_mut_in") =>
                Primitive(CoreResident(CoreResidentOperation::BorrowPinnedMut)),
            Exact("pinned_as_ref") => Primitive(CoreResident(CoreResidentOperation::PinnedAsRef)),
            Exact("pinned_field_mut") => Primitive(CoreResidentPinnedFieldMut),
            Exact("stack_backing_open") =>
                Primitive(CoreResident(CoreResidentOperation::StackBackingOpen)),
            Exact("stack_backing_close") =>
                Primitive(CoreResident(CoreResidentOperation::StackBackingClose)),
            Exact("borrow_slice") => Primitive(CoreResident(CoreResidentOperation::BorrowSlice)),
            Exact("borrow_slice_in") => Primitive(CoreResident(CoreResidentOperation::BorrowSlice)),
            Exact("borrow_slice_mut") =>
                Primitive(CoreResident(CoreResidentOperation::BorrowSliceMut)),
            Exact("borrow_slice_mut_in") =>
                Primitive(CoreResident(CoreResidentOperation::BorrowSliceMut)),
            Exact("adopt_zeroed") => Primitive(CoreResident(CoreResidentOperation::AdoptZeroed)),
            Exact("zero_initialize") =>
                Primitive(CoreResident(CoreResidentOperation::ZeroInitialize)),
            Exact("zero_initialize_in") =>
                Primitive(CoreResident(CoreResidentOperation::ZeroInitialize)),
            Exact("retire_plain") => Primitive(CoreResident(CoreResidentOperation::RetirePlain)),
            Exact("relocate") => Primitive(CoreResident(CoreResidentOperation::Relocate)),
            Exact("relocate_in") => Primitive(CoreResident(CoreResidentOperation::Relocate)),
        }
        CoreEach("memory/each.omg") {
            Exact("empty_quantity") => Primitive(CoreEach(CoreEachOperation::EmptyQuantity)),
            Exact("retire_empty_quantity") =>
                Primitive(CoreEach(CoreEachOperation::RetireEmptyQuantity)),
            Exact("from_one_quantity") => Primitive(CoreEach(CoreEachOperation::FromOneQuantity)),
            Exact("into_one_quantity") => Primitive(CoreEach(CoreEachOperation::IntoOneQuantity)),
            Exact("split_quantity") => Primitive(CoreEach(CoreEachOperation::SplitQuantity)),
            Exact("merge_quantity") => Primitive(CoreEach(CoreEachOperation::MergeQuantity)),
            Exact("empty") => Primitive(CoreEach(CoreEachOperation::Empty)),
            Exact("retire_empty") => Primitive(CoreEach(CoreEachOperation::RetireEmpty)),
            Exact("from_one") => Primitive(CoreEach(CoreEachOperation::FromOne)),
            Exact("into_one") => Primitive(CoreEach(CoreEachOperation::IntoOne)),
            Exact("split") => Primitive(CoreEach(CoreEachOperation::Split)),
            Exact("merge") => Primitive(CoreEach(CoreEachOperation::Merge)),
            Exact("shift_left") => Primitive(CoreEach(CoreEachOperation::ShiftLeft)),
            Exact("shift_right") => Primitive(CoreEach(CoreEachOperation::ShiftRight)),
            Exact("borrow_one") => Primitive(CoreEach(CoreEachOperation::BorrowOne)),
            Exact("borrow_one_mut") => Primitive(CoreEach(CoreEachOperation::BorrowOneMut)),
            Exact("empty_at") => Primitive(CoreEach(CoreEachOperation::Empty)),
            Exact("retire_empty_at") => Primitive(CoreEach(CoreEachOperation::RetireEmpty)),
            Exact("from_one_at") => Primitive(CoreEach(CoreEachOperation::FromOne)),
            Exact("into_one_at") => Primitive(CoreEach(CoreEachOperation::IntoOne)),
            Exact("split_at") => Primitive(CoreEach(CoreEachOperation::Split)),
            Exact("merge_at") => Primitive(CoreEach(CoreEachOperation::Merge)),
            Exact("shift_left_at") => Primitive(CoreEach(CoreEachOperation::ShiftLeft)),
            Exact("shift_right_at") => Primitive(CoreEach(CoreEachOperation::ShiftRight)),
            Exact("borrow_one_at") => Primitive(CoreEach(CoreEachOperation::BorrowOne)),
            Exact("borrow_one_mut_at") => Primitive(CoreEach(CoreEachOperation::BorrowOneMut)),
            Exact("sparse_empty") => Primitive(CoreEach(CoreEachOperation::SparseEmpty)),
            Exact("sparse_retire_empty") =>
                Primitive(CoreEach(CoreEachOperation::SparseRetireEmpty)),
            Exact("sparse_from_one") => Primitive(CoreEach(CoreEachOperation::SparseFromOne)),
            Exact("sparse_from_range") => Primitive(CoreEach(CoreEachOperation::SparseFromRange)),
            Exact("sparse_into_range") => Primitive(CoreEach(CoreEachOperation::SparseIntoRange)),
            Exact("sparse_merge") => Primitive(CoreEach(CoreEachOperation::SparseMerge)),
            Exact("sparse_split_one") => Primitive(CoreEach(CoreEachOperation::SparseSplitOne)),
            Exact("sparse_borrow_one") => Primitive(CoreEach(CoreEachOperation::SparseBorrowOne)),
            Exact("sparse_borrow_one_mut") =>
                Primitive(CoreEach(CoreEachOperation::SparseBorrowOneMut)),
            Exact("sparse_empty_at") => Primitive(CoreEach(CoreEachOperation::SparseEmpty)),
            Exact("sparse_retire_empty_at") =>
                Primitive(CoreEach(CoreEachOperation::SparseRetireEmpty)),
            Exact("sparse_from_one_at") => Primitive(CoreEach(CoreEachOperation::SparseFromOne)),
            Exact("sparse_from_range_at") =>
                Primitive(CoreEach(CoreEachOperation::SparseFromRange)),
            Exact("sparse_into_range_at") =>
                Primitive(CoreEach(CoreEachOperation::SparseIntoRange)),
            Exact("sparse_merge_at") => Primitive(CoreEach(CoreEachOperation::SparseMerge)),
            Exact("sparse_split_one_at") => Primitive(CoreEach(CoreEachOperation::SparseSplitOne)),
            Exact("sparse_borrow_one_at") =>
                Primitive(CoreEach(CoreEachOperation::SparseBorrowOne)),
            Exact("sparse_borrow_one_mut_at") =>
                Primitive(CoreEach(CoreEachOperation::SparseBorrowOneMut)),
        }
        CoreLayout("memory/layout.omg") {
            Exact("Accessor") => SealedIntrinsic::PlacedAccessorTemplate,
        }
        CoreProcessExitNative("process/process_exit_native.omg") {
            Exact("ProcessExitPrimitive") =>
                SealedIntrinsic::HostedPrimitive(HostedOperation::ProcessExit),
        }
        CoreProcessExit("process/process_exit.omg") {
            Exact("ProcessExit::exit_process") =>
                SealedIntrinsic::HostedRequirement(HostedOperation::ProcessExit),
        }
        CoreProgramImage("process/program_image.omg") {
            Exact("ProgramImage::retained_suffix_start") =>
                SealedIntrinsic::FixedImageRequirement(ProgramImageRetainedSuffixStart),
            Exact("ProgramImageNativeProvider::ProgramImage::retained_suffix_start") =>
                SealedIntrinsic::FixedImageRealization(ProgramImageRetainedSuffixStart),
        }
        CoreWasmPrimitives("wasm_primitives.omg") {
            Exact("WasmMemory::grow_pages") =>
                SealedIntrinsic::WasmRequirement(WasmOperation::MemoryGrow),
            Exact("WasmMemoryNativeProvider::WasmMemory::grow_pages") =>
                SealedIntrinsic::WasmRealization(WasmOperation::MemoryGrow),
            Exact("WasmThreads::wait32") =>
                SealedIntrinsic::WasmRequirement(WasmOperation::AtomicWait32),
            Exact("WasmThreadsNativeProvider::WasmThreads::wait32") =>
                SealedIntrinsic::WasmRealization(WasmOperation::AtomicWait32),
            Exact("WasmThreads::wait64") =>
                SealedIntrinsic::WasmRequirement(WasmOperation::AtomicWait64),
            Exact("WasmThreadsNativeProvider::WasmThreads::wait64") =>
                SealedIntrinsic::WasmRealization(WasmOperation::AtomicWait64),
            Exact("WasmThreads::notify") =>
                SealedIntrinsic::WasmRequirement(WasmOperation::AtomicNotify),
            Exact("WasmThreadsNativeProvider::WasmThreads::notify") =>
                SealedIntrinsic::WasmRealization(WasmOperation::AtomicNotify),
            Exact("WasmThreads::atomic_wait64") =>
                SealedIntrinsic::WasmRequirement(WasmOperation::AtomicCellWait64),
            Exact("WasmThreadsNativeProvider::WasmThreads::atomic_wait64") =>
                SealedIntrinsic::WasmRealization(WasmOperation::AtomicCellWait64),
            Exact("WasmThreads::atomic_notify") =>
                SealedIntrinsic::WasmRequirement(WasmOperation::AtomicCellNotify),
            Exact("WasmThreadsNativeProvider::WasmThreads::atomic_notify") =>
                SealedIntrinsic::WasmRealization(WasmOperation::AtomicCellNotify),
        }
        CoreAlphaPrimitives("alpha_primitives.omg") {
            Exact("AlphaConsoleReadBytePrimitive") =>
                SealedIntrinsic::AlphaPrimitive(AlphaOperation::ConsoleReadByte),
            Exact("AlphaConsoleWriteBytePrimitive") =>
                SealedIntrinsic::AlphaPrimitive(AlphaOperation::ConsoleWriteByte),
        }
        CoreStaticInterrupt("hardware/static_interrupt.omg") {
            Exact("X86StaticInterruptScope::run") =>
                SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Install),
            Exact("X86StaticInterruptScope::run_with_state") =>
                SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Install),
            Exact("view_static_interrupt_context") =>
                SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Context),
            Exact("begin_static_interrupt_completion") =>
                SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::BeginCompletion),
            Exact("finish_static_interrupt_completion") =>
                SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::FinishCompletion),
            Exact("view_static_interrupt_arrival_frame") =>
                SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::ArrivalFrame),
        }
        CoreActivation("concurrency/activation.omg") {
            Exact("Activation::try_claim") =>
                SealedIntrinsic::ActivationClaim(ActivationClaimOperation::TryClaim),
            Exact("ActivationClaim::bytes") =>
                SealedIntrinsic::ActivationClaim(ActivationClaimOperation::Bytes),
            Exact("ActivationClaim::release") =>
                SealedIntrinsic::ActivationClaim(ActivationClaimOperation::Release),
            Exact("ActivationClaim") => SealedIntrinsic::ActivationClaimData,
            Exact("park") => SealedIntrinsic::OwnedActivation(ActivationOperation::Park),
            Exact("prepare") => SealedIntrinsic::OwnedActivation(ActivationOperation::Prepare),
            Exact("step_fixed") => SealedIntrinsic::OwnedActivation(ActivationOperation::StepFixed),
            Exact("step_fixed_progress") =>
                SealedIntrinsic::OwnedActivation(ActivationOperation::StepFixedProgress),
            Exact("step_split") => SealedIntrinsic::OwnedActivation(ActivationOperation::StepSplit),
            Exact("step_split_progress") =>
                SealedIntrinsic::OwnedActivation(ActivationOperation::StepSplitProgress),
            Exact("resume") => SealedIntrinsic::OwnedActivation(ActivationOperation::Resume),
            Exact("park_shared") =>
                SealedIntrinsic::OwnedActivation(ActivationOperation::ParkShared),
            Exact("park_mutable") =>
                SealedIntrinsic::OwnedActivation(ActivationOperation::ParkMutable),
            Exact("open_lease") => SealedIntrinsic::OwnedActivation(ActivationOperation::OpenLease),
            Exact("lease_get") => SealedIntrinsic::OwnedActivation(ActivationOperation::LeaseGet),
            Exact("lease_get_mutable") =>
                SealedIntrinsic::OwnedActivation(ActivationOperation::LeaseGetMutable),
            Exact("resume_lease") =>
                SealedIntrinsic::OwnedActivation(ActivationOperation::ResumeLease),
        }
        CoreProvider("types/provider.omg") {
            Exact("Provider") => SealedIntrinsic::OwnedProviderData,
        }
        CoreTask("concurrency/task.omg") {
            Exact("TaskRuntime::start") => SealedIntrinsic::TaskRuntimeStart,
            Exact("TaskRuntime::try_start") => SealedIntrinsic::TaskRuntimeTryStart,
        }
        CoreUefiHandoffTermination("process/uefi_handoff_termination.omg") {
            Exact("UefiOsHandoffTermination::transfer") =>
                SealedIntrinsic::UefiHandoffTermination(UefiHandoffOperation::Transfer),
            Exact("UefiOsHandoffTermination::firmware_return") =>
                SealedIntrinsic::UefiHandoffTermination(UefiHandoffOperation::FirmwareReturn),
        }
        CoreSecret("secret.omg") {
            Exact("select") =>
                SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Secret(SecretPrimitive::Select)),
            Exact("declassify") =>
                SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Secret(SecretPrimitive::Declassify)),
        }
    }
};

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
