// We list the bundled `core` declarations (`CoreVocabulary`) and whole bundled
// files (`CoreSource`) that typed checking must recognize by identity -- the
// services, tokens, domains, proof lemmas, and private primitives that typing
// rules are written against. `CoreVocabularyCatalog::match_declaration` and
// `match_source` resolve the package-relative path and classify the declaration
// before calling the caller's `matches_source` byte check, so ordinary
// declarations pay zero byte-comparison work. Source consumers establish
// toolchain origin first; source-free receivers join the retained declaration
// owner to the catalog's source commitment, so lookalike user declarations or
// edited toolchain files stay ordinary code.

// Scope boundary: recognition grants identity only, never compiler custody.
// Compiler-supplied execution belongs exclusively to `sealed_intrinsics`, and
// the two tables share no variants so neither can be mistaken for the other.

// Provenance: lookup and path-consistency tests live in `tests.rs` beside this
// file, and `UnsafeAtomSet` wire-compatibility tests live at the bottom of
// this file.

use crate::bundled_files::BundledFile;
use crate::sealed_intrinsics::{BundledDeclaration, SealedDeclaration};
use std::path::Path;

/// A core declaration that typed rules recognize by identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoreVocabulary {
    /// The owner-defined resource projection trait in core `content.omg`.
    Content,
    /// Proof algebras accepted by the bundled Content trait.
    IntervalSet,
    CountedQuantity,
    /// The proof-natural constructor family in core nat.omg.
    ProofNatural,
    NaturalAddition,
    NaturalMultiplication,
    NaturalOne,
    NaturalFromU64,
    NaturalFromU128,
    /// `succ_of_sub_between` in core nat.omg, cited by fuel sufficiency laws
    /// for machines recursing on a computed natural.
    NaturalFuelBound,
    /// Lemmas in core nat.omg cited by fuel-based recursive equations:
    /// `not_succ_le_self`, `not_succ_le_zero`, and `le_of_succ_le_succ`.
    NaturalFuelGuard,
    NaturalFuelExhausted,
    NaturalFuelStep,
    /// Lemmas in core nat.omg cited by fuel induction proofs:
    /// `sub_self`, `not_lt_of_le_zero`, and `le_of_lt_of_sub_between`.
    NaturalSubSelf,
    NaturalFuelInductionExhausted,
    NaturalFuelInductionStep,
    /// The ordinary `Never` data declaration in core `never.omg`.
    /// This identifies a nominal ABI result; it proves no inhabitedness.
    Never,
    /// Core arithmetic-policy domains in `numeric_policy/numeric_policy.omg`.
    WrappingPolicy,
    SaturatingPolicy,
    TrappingPolicy,
    /// The proof-only meaning, format type and two IEEE format constants.
    FloatMeaning,
    FloatFormat,
    FloatClass,
    FloatBinary32,
    FloatBinary64,
    OpaqueRepresentation,
    PrivateCallbackSlot,
    AccessCustody,
    FixedLayoutPlan,
    /// The `MachineControl` service in core `assembly.omg`.
    MachineControlService,
    /// The `PortIo` service in core `assembly.omg`.
    PortIoService,
    InterruptControlService,
    InterruptEntryService,
    RootMemoryAccessService,
    StandardInputService,
    StandardOutputService,
    StandardErrorService,
    ProcessArgumentsService,
    ProcessExitService,
    WaitWakeService,
    /// One of core `network_authority.omg`'s capability-only services.
    NetworkService(NetworkService),
    UnsafeService,
    UnsafeAtom(UnsafeAtom),
    NativeImageLoadService,
    /// One of core `filesystem_authority.omg`'s capability-only services.
    FilesystemService(FilesystemService),
    /// A private segment-selector primitive in core `code_segment.omg` or
    /// `data_segment.omg`.
    SegmentSelector(SegmentSelectorOperation),
    /// A private task-register primitive in core `task_register.omg`.
    TaskRegister(TaskRegisterOperation),
    /// Core `interrupt.omg`'s linear `InterruptAcknowledgement` token.
    InterruptAcknowledgement,
    /// Core `interrupt.omg`'s `InterruptAcknowledgement::Pending` domain.
    InterruptAcknowledgementPending,
    /// Core `interrupt.omg`'s `InterruptAcknowledgementCompletion` trait.
    InterruptAcknowledgementCompletion,
    /// Its `complete` requirement.
    InterruptAcknowledgementCompletionComplete,
    /// Core `static_interrupt.omg`'s `StaticInterruptCompletionPermit` token.
    StaticInterruptCompletionPermit,
    /// A reflection operation or result type in core `reflect.omg`.
    Reflection(ReflectionDeclaration),
    /// The semantic access policy requirement and its result vocabulary.
    AccessPolicy,
    AccessPolicyPlan,
    AccessPlan,
    /// Core `extent.omg`'s linear `Extent` storage data.
    Extent,
    /// One of `Extent`'s declared domains in `extent.omg`.
    ExtentDomain(ExtentDomain),
    /// The `ProgramStorageEntry` arrival trait in `extent.omg`.
    ProgramStorageEntry,
    /// Core `run.omg`'s dense storage type.
    Run,
    /// Core `fixed_vec.omg`'s `FixedVec<T, N>` data.
    FixedVec,
    /// A primitive instruction-effect proposition in core `assembly_model.omg`.
    AssemblyEffect(AssemblyEffect),
    /// A native-binding vocabulary type in core `external_binding.omg`.
    ExternalBinding(ExternalBindingVocabulary),
    /// Core `integer.omg`'s integer-type metadata query or result type.
    IntegerCarrier(IntegerCarrierDeclaration),
    /// Core `integer.omg`'s checked mathematical quotient or remainder.
    IntegerMath(IntegerMathDeclaration),
}

/// Specific Product opt-ins under the memberless core `Unsafe` parent.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum UnsafeAtom {
    RawMemoryRead,
    RawMemoryWrite,
    BorrowMutabilityUpgrade,
    ForeignCodeExecution,
}

impl UnsafeAtom {
    pub const ALL: [Self; 4] = [
        Self::RawMemoryRead,
        Self::RawMemoryWrite,
        Self::BorrowMutabilityUpgrade,
        Self::ForeignCodeExecution,
    ];

    const fn bit(self) -> u8 {
        match self {
            Self::RawMemoryRead => 1 << 0,
            Self::RawMemoryWrite => 1 << 1,
            Self::BorrowMutabilityUpgrade => 1 << 2,
            Self::ForeignCodeExecution => 1 << 3,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::RawMemoryRead => "RawMemoryRead",
            Self::RawMemoryWrite => "RawMemoryWrite",
            Self::BorrowMutabilityUpgrade => "BorrowMutabilityUpgrade",
            Self::ForeignCodeExecution => "ForeignCodeExecution",
        }
    }
}

/// Compact 1-byte bitset of enabled `UnsafeAtom` opt-ins, iterating in canonical
/// `UnsafeAtom` declaration order with byte-identical `record_storage` encoding
/// to `BTreeSet<UnsafeAtom>`.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnsafeAtomSet(u8);

impl UnsafeAtomSet {
    pub const fn new() -> Self {
        Self(0)
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn len(self) -> usize {
        self.0.count_ones() as usize
    }

    pub const fn insert(&mut self, atom: UnsafeAtom) -> bool {
        let bit = atom.bit();
        let inserted = (self.0 & bit) == 0;
        self.0 |= bit;
        inserted
    }

    pub fn contains(self, atom: impl std::borrow::Borrow<UnsafeAtom>) -> bool {
        (self.0 & atom.borrow().bit()) != 0
    }

    pub const fn iter(self) -> UnsafeAtomSetIter {
        UnsafeAtomSetIter {
            bits: self.0,
            index: 0,
        }
    }
}

impl std::fmt::Debug for UnsafeAtomSet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

#[derive(Clone, Copy, Debug)]
pub struct UnsafeAtomSetIter {
    bits: u8,     // Bitmask indexed by `UnsafeAtom::ALL` position (bits 0..4).
    index: usize, // Next bit index to inspect in `0..=UnsafeAtom::ALL.len()`.
}

impl Iterator for UnsafeAtomSetIter {
    type Item = &'static UnsafeAtom;

    fn next(&mut self) -> Option<Self::Item> {
        while self.index < UnsafeAtom::ALL.len() {
            let i = self.index;
            self.index += 1;
            if (self.bits & (1u8 << i)) != 0 {
                return Some(&UnsafeAtom::ALL[i]);
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = (self.bits >> self.index).count_ones() as usize;
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for UnsafeAtomSetIter {}
impl std::iter::FusedIterator for UnsafeAtomSetIter {}

impl IntoIterator for &UnsafeAtomSet {
    type Item = &'static UnsafeAtom;
    type IntoIter = UnsafeAtomSetIter;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl IntoIterator for UnsafeAtomSet {
    type Item = UnsafeAtom;
    type IntoIter = std::iter::Copied<UnsafeAtomSetIter>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter().copied()
    }
}

impl FromIterator<UnsafeAtom> for UnsafeAtomSet {
    fn from_iter<T: IntoIterator<Item = UnsafeAtom>>(iter: T) -> Self {
        let mut set = Self::new();
        for atom in iter {
            set.insert(atom);
        }
        set
    }
}

impl Extend<UnsafeAtom> for UnsafeAtomSet {
    fn extend<T: IntoIterator<Item = UnsafeAtom>>(&mut self, iter: T) {
        for atom in iter {
            self.insert(atom);
        }
    }
}

impl<const N: usize> From<[UnsafeAtom; N]> for UnsafeAtomSet {
    fn from(atoms: [UnsafeAtom; N]) -> Self {
        atoms.into_iter().collect()
    }
}

impl record_storage::Record for UnsafeAtomSet {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.sequence(self.len())?;
        for atom in self {
            atom.write(output)?;
        }
        Ok(())
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let length = input.sequence::<UnsafeAtom>()?;
        let mut values = Self::new();
        for _ in 0..length {
            if !values.insert(UnsafeAtom::read(input)?) {
                return Err(input.error("duplicate set entry"));
            }
        }
        Ok(values)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NetworkService {
    Network,
    ResolveName,
    InitiateContact,
    Serve,
    Send,
    Receive,
}

impl NetworkService {
    pub const ALL: [Self; 6] = [
        Self::Network,
        Self::ResolveName,
        Self::InitiateContact,
        Self::Serve,
        Self::Send,
        Self::Receive,
    ];
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FilesystemService {
    ContentRead,
    ContentWrite,
    MetadataQuery,
    MetadataMutation,
    DirectoryEnumeration,
    NamespaceMutation,
}

impl FilesystemService {
    pub const ALL: [Self; 6] = [
        Self::ContentRead,
        Self::ContentWrite,
        Self::MetadataQuery,
        Self::MetadataMutation,
        Self::DirectoryEnumeration,
        Self::NamespaceMutation,
    ];
}

/// Declarations in `integer.omg` for integer-family classification and
/// fixed-width metadata (`wiki/spec/language/numeric_values.md`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntegerCarrierDeclaration {
    /// `carrier<T>()`, resolved from the type argument.
    Query,
    /// `Carrier`, the metadata record returned by `carrier<T>()`.
    Carrier,
    /// `bounds<T>()`, resolved to the fixed-width endpoints of `T`.
    BoundsQuery,
    /// `Bounds<T>`, the endpoint record returned by `bounds<T>()`.
    Bounds,
}

/// The `integer.omg` checked mathematical quotient and remainder declarations
/// (`wiki/spec/proofs/contracts.md`, "Total arithmetic").
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntegerMathDeclaration {
    /// `|integer|::quotient(dividend, divisor)`, truncating toward zero.
    Quotient,
    /// `|integer|::remainder(dividend, divisor)`, corresponding remainder.
    Remainder,
}

/// Instruction effects supplied by the authenticated assembly model.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AssemblyEffect {
    PortWritten,
    ModelSpecificWritten,
    AtomicReleaseWritten,
}

/// The native-binding vocabulary types in `external_binding.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExternalBindingVocabulary {
    FunctionFieldBinding,
    ForeignBinding,
    DllImport,
    ForeignExport,
}

/// The domains `extent.omg` declares over `Extent`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExtentDomain {
    Vacant,
    Resident,
    Granted,
}

impl ExtentDomain {
    /// The domain's declared member name, as checking spells it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Vacant => "Vacant",
            Self::Resident => "Resident",
            Self::Granted => "Granted",
        }
    }
}

/// The `reflect.omg` declarations reflection elaboration is written against.
/// They live in module `reflect`, so their package paths carry that prefix.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReflectionDeclaration {
    /// `schema<T>()`.
    Schema,
    /// `fields(type)`, an ordered collection of FieldInfo values.
    Fields,
    FieldCollection,
    /// `callable(declaration)`, an uninvoked declaration selector.
    Callable,
    /// `field(declaration)`, an uninvoked field selector.
    Field,
    /// `case_of(declaration)`, an uninvoked sum case selector.
    CaseOf,
    /// `parameter(declaration)`, an uninvoked boundary-formal selector.
    Parameter,
    /// `CallableInfo`, the descriptive result of `callable`.
    CallableInfo,
    /// `TypeSchema`, the result of `schema`.
    TypeSchema,
    /// `CaseInfo`, active-case metadata.
    CaseInfo,
    /// `FieldInfo`, field metadata.
    FieldInfo,
    ParameterInfo,
    VisitRuntimeFields,
    VisitRuntimeFieldsMut,
    InspectRecordFields,
    VisitActiveFields,
    VisitActiveFieldsMut,
}

impl ReflectionDeclaration {
    /// These queries inspect a source operand before ordinary value construction.
    pub fn is_declaration_query(self) -> bool {
        matches!(
            self,
            Self::Schema
                | Self::Fields
                | Self::Callable
                | Self::Field
                | Self::CaseOf
                | Self::Parameter
        )
    }
}

impl CoreVocabulary {
    /// Whether this is the `extent.omg` domain declared with member `name`.
    /// Names `extent.omg` does not declare never match.
    pub fn is_extent_domain_named(self, name: &str) -> bool {
        matches!(self, Self::ExtentDomain(domain) if domain.name() == name)
    }

    /// Returns true for core nat.omg fuel lemmas read alongside the naturals.
    pub const fn is_natural_fuel_lemma(self) -> bool {
        matches!(
            self,
            Self::NaturalFuelBound
                | Self::NaturalFuelGuard
                | Self::NaturalFuelExhausted
                | Self::NaturalFuelStep
                | Self::NaturalSubSelf
                | Self::NaturalFuelInductionExhausted
                | Self::NaturalFuelInductionStep
        )
    }
}

/// The selector primitives of the two segment files.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SegmentSelectorOperation {
    ReloadCode,
    ReadCode,
    ReloadData,
    ReadData,
    ReadExtra,
    ReadStack,
    ReadFs,
    ReadGs,
}

/// The task-register primitives.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TaskRegisterOperation {
    Activate,
    Read,
}

struct CoreVocabularyRow {
    file: &'static str, // Must match `source.core_relative_path()` (verified in `tests.rs`).
    declaration: &'static str, // Exact package-relative declaration path inside `file`.
    source: BundledFile,
    vocabulary: CoreVocabulary,
}

const fn row(
    file: &'static str,
    declaration: &'static str,
    source: BundledFile,
    vocabulary: CoreVocabulary,
) -> CoreVocabularyRow {
    CoreVocabularyRow {
        file,
        declaration,
        source,
        vocabulary,
    }
}

const fn selector(
    file: &'static str,
    declaration: &'static str,
    source: BundledFile,
    operation: SegmentSelectorOperation,
) -> CoreVocabularyRow {
    row(
        file,
        declaration,
        source,
        CoreVocabulary::SegmentSelector(operation),
    )
}

const ROWS: &[CoreVocabularyRow] = &[
    row(
        "memory/content.omg",
        "Content",
        BundledFile::CoreContent,
        CoreVocabulary::Content,
    ),
    row(
        "numeric/numeric_policy.omg",
        "Wrapping",
        BundledFile::CoreNumericPolicy,
        CoreVocabulary::WrappingPolicy,
    ),
    row(
        "numeric/numeric_policy.omg",
        "Saturating",
        BundledFile::CoreNumericPolicy,
        CoreVocabulary::SaturatingPolicy,
    ),
    row(
        "numeric/numeric_policy.omg",
        "Trapping",
        BundledFile::CoreNumericPolicy,
        CoreVocabulary::TrappingPolicy,
    ),
    row(
        "memory/content.omg",
        "IntervalSet",
        BundledFile::CoreContent,
        CoreVocabulary::IntervalSet,
    ),
    row(
        "memory/content.omg",
        "CountedQuantity",
        BundledFile::CoreContent,
        CoreVocabulary::CountedQuantity,
    ),
    row(
        "math/nat.omg",
        "Nat",
        BundledFile::CoreNat,
        CoreVocabulary::ProofNatural,
    ),
    row(
        "math/nat.omg",
        "add",
        BundledFile::CoreNat,
        CoreVocabulary::NaturalAddition,
    ),
    row(
        "math/nat.omg",
        "mul",
        BundledFile::CoreNat,
        CoreVocabulary::NaturalMultiplication,
    ),
    row(
        "math/natural_projection.omg",
        "one",
        BundledFile::CoreNaturalProjection,
        CoreVocabulary::NaturalOne,
    ),
    row(
        "math/natural_projection.omg",
        "from_u64",
        BundledFile::CoreNaturalProjection,
        CoreVocabulary::NaturalFromU64,
    ),
    row(
        "math/natural_projection.omg",
        "from_u128",
        BundledFile::CoreNaturalProjection,
        CoreVocabulary::NaturalFromU128,
    ),
    row(
        "math/nat.omg",
        "succ_of_sub_between",
        BundledFile::CoreNat,
        CoreVocabulary::NaturalFuelBound,
    ),
    row(
        "math/nat.omg",
        "not_succ_le_self",
        BundledFile::CoreNat,
        CoreVocabulary::NaturalFuelGuard,
    ),
    row(
        "math/nat.omg",
        "not_succ_le_zero",
        BundledFile::CoreNat,
        CoreVocabulary::NaturalFuelExhausted,
    ),
    row(
        "math/nat.omg",
        "le_of_succ_le_succ",
        BundledFile::CoreNat,
        CoreVocabulary::NaturalFuelStep,
    ),
    row(
        "math/nat.omg",
        "sub_self",
        BundledFile::CoreNat,
        CoreVocabulary::NaturalSubSelf,
    ),
    row(
        "math/nat.omg",
        "not_lt_of_le_zero",
        BundledFile::CoreNat,
        CoreVocabulary::NaturalFuelInductionExhausted,
    ),
    row(
        "math/nat.omg",
        "le_of_lt_of_sub_between",
        BundledFile::CoreNat,
        CoreVocabulary::NaturalFuelInductionStep,
    ),
    row(
        "authority/native_execution_authority.omg",
        "NativeImageLoad",
        BundledFile::CoreNativeExecutionAuthority,
        CoreVocabulary::NativeImageLoadService,
    ),
    row(
        "memory/unsafe.omg",
        "Unsafe",
        BundledFile::CoreUnsafe,
        CoreVocabulary::UnsafeService,
    ),
    row(
        "memory/unsafe.omg",
        UnsafeAtom::RawMemoryRead.name(),
        BundledFile::CoreUnsafe,
        CoreVocabulary::UnsafeAtom(UnsafeAtom::RawMemoryRead),
    ),
    row(
        "memory/unsafe.omg",
        UnsafeAtom::RawMemoryWrite.name(),
        BundledFile::CoreUnsafe,
        CoreVocabulary::UnsafeAtom(UnsafeAtom::RawMemoryWrite),
    ),
    row(
        "memory/unsafe.omg",
        UnsafeAtom::BorrowMutabilityUpgrade.name(),
        BundledFile::CoreUnsafe,
        CoreVocabulary::UnsafeAtom(UnsafeAtom::BorrowMutabilityUpgrade),
    ),
    row(
        "memory/unsafe.omg",
        UnsafeAtom::ForeignCodeExecution.name(),
        BundledFile::CoreUnsafe,
        CoreVocabulary::UnsafeAtom(UnsafeAtom::ForeignCodeExecution),
    ),
    row(
        "authority/network_authority.omg",
        "Network",
        BundledFile::CoreNetworkAuthority,
        CoreVocabulary::NetworkService(NetworkService::Network),
    ),
    row(
        "authority/network_authority.omg",
        "NetworkResolveName",
        BundledFile::CoreNetworkAuthority,
        CoreVocabulary::NetworkService(NetworkService::ResolveName),
    ),
    row(
        "authority/network_authority.omg",
        "NetworkInitiateContact",
        BundledFile::CoreNetworkAuthority,
        CoreVocabulary::NetworkService(NetworkService::InitiateContact),
    ),
    row(
        "authority/network_authority.omg",
        "NetworkServe",
        BundledFile::CoreNetworkAuthority,
        CoreVocabulary::NetworkService(NetworkService::Serve),
    ),
    row(
        "authority/network_authority.omg",
        "NetworkSend",
        BundledFile::CoreNetworkAuthority,
        CoreVocabulary::NetworkService(NetworkService::Send),
    ),
    row(
        "authority/network_authority.omg",
        "NetworkReceive",
        BundledFile::CoreNetworkAuthority,
        CoreVocabulary::NetworkService(NetworkService::Receive),
    ),
    row(
        "authority/filesystem_authority.omg",
        "FilesystemContentRead",
        BundledFile::CoreFilesystemAuthority,
        CoreVocabulary::FilesystemService(FilesystemService::ContentRead),
    ),
    row(
        "authority/filesystem_authority.omg",
        "FilesystemContentWrite",
        BundledFile::CoreFilesystemAuthority,
        CoreVocabulary::FilesystemService(FilesystemService::ContentWrite),
    ),
    row(
        "authority/filesystem_authority.omg",
        "FilesystemMetadataQuery",
        BundledFile::CoreFilesystemAuthority,
        CoreVocabulary::FilesystemService(FilesystemService::MetadataQuery),
    ),
    row(
        "authority/filesystem_authority.omg",
        "FilesystemMetadataMutation",
        BundledFile::CoreFilesystemAuthority,
        CoreVocabulary::FilesystemService(FilesystemService::MetadataMutation),
    ),
    row(
        "authority/filesystem_authority.omg",
        "DirectoryEnumeration",
        BundledFile::CoreFilesystemAuthority,
        CoreVocabulary::FilesystemService(FilesystemService::DirectoryEnumeration),
    ),
    row(
        "authority/filesystem_authority.omg",
        "FilesystemNamespaceMutation",
        BundledFile::CoreFilesystemAuthority,
        CoreVocabulary::FilesystemService(FilesystemService::NamespaceMutation),
    ),
    row(
        "float/float_operations.omg",
        "FloatClass",
        BundledFile::CoreFloatOperations,
        CoreVocabulary::FloatClass,
    ),
    row(
        "float/float_meaning.omg",
        "FloatMeaning",
        BundledFile::CoreFloatMeaning,
        CoreVocabulary::FloatMeaning,
    ),
    row(
        "float/float_format.omg",
        "FloatFormat",
        BundledFile::CoreFloatFormat,
        CoreVocabulary::FloatFormat,
    ),
    row(
        "float/float_format.omg",
        "FloatFormat::BINARY32",
        BundledFile::CoreFloatFormat,
        CoreVocabulary::FloatBinary32,
    ),
    row(
        "float/float_format.omg",
        "FloatFormat::BINARY64",
        BundledFile::CoreFloatFormat,
        CoreVocabulary::FloatBinary64,
    ),
    row(
        "types/never.omg",
        "Never",
        BundledFile::CoreNever,
        CoreVocabulary::Never,
    ),
    row(
        "memory/representation.omg",
        "OpaqueRepresentation",
        BundledFile::CoreRepresentation,
        CoreVocabulary::OpaqueRepresentation,
    ),
    row(
        "memory/layout.omg",
        "PrivateCallbackSlot",
        BundledFile::CoreLayout,
        CoreVocabulary::PrivateCallbackSlot,
    ),
    row(
        "memory/layout.omg",
        "AccessCustody",
        BundledFile::CoreLayout,
        CoreVocabulary::AccessCustody,
    ),
    row(
        "memory/layout.omg",
        "Layout::plan",
        BundledFile::CoreLayout,
        CoreVocabulary::FixedLayoutPlan,
    ),
    row(
        "memory/layout.omg",
        "AccessPolicy",
        BundledFile::CoreLayout,
        CoreVocabulary::AccessPolicy,
    ),
    row(
        "memory/layout.omg",
        "AccessPolicy::plan",
        BundledFile::CoreLayout,
        CoreVocabulary::AccessPolicyPlan,
    ),
    row(
        "memory/layout.omg",
        "AccessPlan",
        BundledFile::CoreLayout,
        CoreVocabulary::AccessPlan,
    ),
    row(
        "hardware/assembly.omg",
        "InterruptControl",
        BundledFile::CoreAssembly,
        CoreVocabulary::InterruptControlService,
    ),
    row(
        "hardware/assembly.omg",
        "RootMemoryAccess",
        BundledFile::CoreAssembly,
        CoreVocabulary::RootMemoryAccessService,
    ),
    row(
        "hardware/interrupt.omg",
        "InterruptEntry",
        BundledFile::CoreInterrupt,
        CoreVocabulary::InterruptEntryService,
    ),
    row(
        "authority/process_authority.omg",
        "StandardInput",
        BundledFile::CoreProcessAuthority,
        CoreVocabulary::StandardInputService,
    ),
    row(
        "authority/process_authority.omg",
        "StandardOutput",
        BundledFile::CoreProcessAuthority,
        CoreVocabulary::StandardOutputService,
    ),
    row(
        "authority/process_authority.omg",
        "StandardError",
        BundledFile::CoreProcessAuthority,
        CoreVocabulary::StandardErrorService,
    ),
    row(
        "authority/process_authority.omg",
        "ProcessArguments",
        BundledFile::CoreProcessAuthority,
        CoreVocabulary::ProcessArgumentsService,
    ),
    row(
        "process/process_exit.omg",
        "ProcessExit",
        BundledFile::CoreProcessExit,
        CoreVocabulary::ProcessExitService,
    ),
    row(
        "concurrency/wait_wake.omg",
        "WaitWake",
        BundledFile::CoreWaitWake,
        CoreVocabulary::WaitWakeService,
    ),
    row(
        "hardware/assembly.omg",
        "MachineControl",
        BundledFile::CoreAssembly,
        CoreVocabulary::MachineControlService,
    ),
    row(
        "hardware/assembly.omg",
        "PortIo",
        BundledFile::CoreAssembly,
        CoreVocabulary::PortIoService,
    ),
    selector(
        "hardware/code_segment.omg",
        "reload_code_segment",
        BundledFile::CoreCodeSegment,
        SegmentSelectorOperation::ReloadCode,
    ),
    selector(
        "hardware/code_segment.omg",
        "read_code_selector",
        BundledFile::CoreCodeSegment,
        SegmentSelectorOperation::ReadCode,
    ),
    selector(
        "hardware/data_segment.omg",
        "reload_data_segments",
        BundledFile::CoreDataSegment,
        SegmentSelectorOperation::ReloadData,
    ),
    selector(
        "hardware/data_segment.omg",
        "read_data_selector",
        BundledFile::CoreDataSegment,
        SegmentSelectorOperation::ReadData,
    ),
    selector(
        "hardware/data_segment.omg",
        "read_extra_selector",
        BundledFile::CoreDataSegment,
        SegmentSelectorOperation::ReadExtra,
    ),
    selector(
        "hardware/data_segment.omg",
        "read_stack_selector",
        BundledFile::CoreDataSegment,
        SegmentSelectorOperation::ReadStack,
    ),
    selector(
        "hardware/data_segment.omg",
        "read_fs_selector",
        BundledFile::CoreDataSegment,
        SegmentSelectorOperation::ReadFs,
    ),
    selector(
        "hardware/data_segment.omg",
        "read_gs_selector",
        BundledFile::CoreDataSegment,
        SegmentSelectorOperation::ReadGs,
    ),
    row(
        "hardware/task_register.omg",
        "activate_task_register",
        BundledFile::CoreTaskRegister,
        CoreVocabulary::TaskRegister(TaskRegisterOperation::Activate),
    ),
    row(
        "hardware/task_register.omg",
        "read_task_register",
        BundledFile::CoreTaskRegister,
        CoreVocabulary::TaskRegister(TaskRegisterOperation::Read),
    ),
    row(
        "hardware/interrupt.omg",
        "InterruptAcknowledgement",
        BundledFile::CoreInterrupt,
        CoreVocabulary::InterruptAcknowledgement,
    ),
    row(
        "hardware/interrupt.omg",
        "InterruptAcknowledgement::Pending",
        BundledFile::CoreInterrupt,
        CoreVocabulary::InterruptAcknowledgementPending,
    ),
    row(
        "hardware/interrupt.omg",
        "InterruptAcknowledgementCompletion",
        BundledFile::CoreInterrupt,
        CoreVocabulary::InterruptAcknowledgementCompletion,
    ),
    row(
        "hardware/interrupt.omg",
        "InterruptAcknowledgementCompletion::complete",
        BundledFile::CoreInterrupt,
        CoreVocabulary::InterruptAcknowledgementCompletionComplete,
    ),
    row(
        "hardware/static_interrupt.omg",
        "StaticInterruptCompletionPermit",
        BundledFile::CoreStaticInterrupt,
        CoreVocabulary::StaticInterruptCompletionPermit,
    ),
    row(
        "types/reflect.omg",
        "schema",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::Schema),
    ),
    row(
        "types/reflect.omg",
        "fields",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::Fields),
    ),
    row(
        "types/reflect.omg",
        "FieldCollection",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::FieldCollection),
    ),
    row(
        "numeric/integer.omg",
        "carrier",
        BundledFile::CoreInteger,
        CoreVocabulary::IntegerCarrier(IntegerCarrierDeclaration::Query),
    ),
    row(
        "numeric/integer.omg",
        "Carrier",
        BundledFile::CoreInteger,
        CoreVocabulary::IntegerCarrier(IntegerCarrierDeclaration::Carrier),
    ),
    row(
        "numeric/integer.omg",
        "bounds",
        BundledFile::CoreInteger,
        CoreVocabulary::IntegerCarrier(IntegerCarrierDeclaration::BoundsQuery),
    ),
    row(
        "numeric/integer.omg",
        "Bounds",
        BundledFile::CoreInteger,
        CoreVocabulary::IntegerCarrier(IntegerCarrierDeclaration::Bounds),
    ),
    row(
        "numeric/integer.omg",
        "quotient",
        BundledFile::CoreInteger,
        CoreVocabulary::IntegerMath(IntegerMathDeclaration::Quotient),
    ),
    row(
        "numeric/integer.omg",
        "remainder",
        BundledFile::CoreInteger,
        CoreVocabulary::IntegerMath(IntegerMathDeclaration::Remainder),
    ),
    row(
        "types/reflect.omg",
        "TypeSchema",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::TypeSchema),
    ),
    row(
        "types/reflect.omg",
        "callable",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::Callable),
    ),
    row(
        "types/reflect.omg",
        "case_of",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::CaseOf),
    ),
    row(
        "types/reflect.omg",
        "field",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::Field),
    ),
    row(
        "types/reflect.omg",
        "parameter",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::Parameter),
    ),
    row(
        "types/reflect.omg",
        "ParameterInfo",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::ParameterInfo),
    ),
    row(
        "types/reflect.omg",
        "CallableInfo",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::CallableInfo),
    ),
    row(
        "types/reflect.omg",
        "CaseInfo",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::CaseInfo),
    ),
    row(
        "types/reflect.omg",
        "FieldInfo",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::FieldInfo),
    ),
    row(
        "types/reflect.omg",
        "visit_runtime_fields",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::VisitRuntimeFields),
    ),
    row(
        "types/reflect.omg",
        "visit_runtime_fields_mut",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::VisitRuntimeFieldsMut),
    ),
    row(
        "types/reflect.omg",
        "inspect_record_fields",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::InspectRecordFields),
    ),
    row(
        "types/reflect.omg",
        "visit_active_fields",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::VisitActiveFields),
    ),
    row(
        "types/reflect.omg",
        "visit_active_fields_mut",
        BundledFile::CoreReflect,
        CoreVocabulary::Reflection(ReflectionDeclaration::VisitActiveFieldsMut),
    ),
    row(
        "memory/extent.omg",
        "Extent",
        BundledFile::CoreExtent,
        CoreVocabulary::Extent,
    ),
    row(
        "memory/extent.omg",
        "Extent::Vacant",
        BundledFile::CoreExtent,
        CoreVocabulary::ExtentDomain(ExtentDomain::Vacant),
    ),
    // Generic `Extent::Resident<P, T>` uses `Extent` as its type, so its path matches.
    row(
        "memory/extent.omg",
        "Extent::Resident",
        BundledFile::CoreExtent,
        CoreVocabulary::ExtentDomain(ExtentDomain::Resident),
    ),
    row(
        "memory/extent.omg",
        "Extent::Granted",
        BundledFile::CoreExtent,
        CoreVocabulary::ExtentDomain(ExtentDomain::Granted),
    ),
    row(
        "memory/extent.omg",
        "ProgramStorageEntry",
        BundledFile::CoreExtent,
        CoreVocabulary::ProgramStorageEntry,
    ),
    row(
        "memory/run.omg",
        "Run",
        BundledFile::CoreRun,
        CoreVocabulary::Run,
    ),
    row(
        "collections/fixed_vec.omg",
        "FixedVec",
        BundledFile::CoreFixedVec,
        CoreVocabulary::FixedVec,
    ),
    row(
        "hardware/assembly_model.omg",
        "port_written",
        BundledFile::CoreAssemblyModel,
        CoreVocabulary::AssemblyEffect(AssemblyEffect::PortWritten),
    ),
    row(
        "hardware/assembly_model.omg",
        "model_specific_written",
        BundledFile::CoreAssemblyModel,
        CoreVocabulary::AssemblyEffect(AssemblyEffect::ModelSpecificWritten),
    ),
    row(
        "hardware/assembly_model.omg",
        "atomic_release_written",
        BundledFile::CoreAssemblyModel,
        CoreVocabulary::AssemblyEffect(AssemblyEffect::AtomicReleaseWritten),
    ),
    row(
        "process/external_binding.omg",
        "FunctionFieldBinding",
        BundledFile::CoreExternalBinding,
        CoreVocabulary::ExternalBinding(ExternalBindingVocabulary::FunctionFieldBinding),
    ),
    row(
        "process/external_binding.omg",
        "ForeignBinding",
        BundledFile::CoreExternalBinding,
        CoreVocabulary::ExternalBinding(ExternalBindingVocabulary::ForeignBinding),
    ),
    row(
        "process/external_binding.omg",
        "DllImport",
        BundledFile::CoreExternalBinding,
        CoreVocabulary::ExternalBinding(ExternalBindingVocabulary::DllImport),
    ),
    row(
        "process/external_binding.omg",
        "ForeignExport",
        BundledFile::CoreExternalBinding,
        CoreVocabulary::ExternalBinding(ExternalBindingVocabulary::ForeignExport),
    ),
];

// Bundled core files whose declarations checking recognizes by their own
// hermetic identity rather than a per-declaration row: the consumer still
// compares the exact identity, and this enum certifies only that the symbol
// came from this exact bundled file behind the toolchain-origin gate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoreSource {
    Activation,
    Content,
    Atomic,
    Relation,
    FloatOperations,
    FloatFormat,
    FloatMeaning,
    Layout,
    Run,
    CodeLayout,
    Foundation,
}

#[cfg(test)]
const CORE_SOURCES: &[(CoreSource, &str, BundledFile)] = &[
    (
        CoreSource::Activation,
        "concurrency/activation.omg",
        BundledFile::CoreActivation,
    ),
    (
        CoreSource::Atomic,
        "concurrency/atomic.omg",
        BundledFile::CoreAtomic,
    ),
    (
        CoreSource::Content,
        "memory/content.omg",
        BundledFile::CoreContent,
    ),
    (
        CoreSource::Relation,
        "proof/relation.omg",
        BundledFile::CoreRelation,
    ),
    (
        CoreSource::FloatOperations,
        "float/float_operations.omg",
        BundledFile::CoreFloatOperations,
    ),
    (
        CoreSource::FloatFormat,
        "float/float_format.omg",
        BundledFile::CoreFloatFormat,
    ),
    (
        CoreSource::FloatMeaning,
        "float/float_meaning.omg",
        BundledFile::CoreFloatMeaning,
    ),
    (
        CoreSource::Foundation,
        "proof/foundation.omg",
        BundledFile::CoreFoundation,
    ),
    (
        CoreSource::Layout,
        "memory/layout.omg",
        BundledFile::CoreLayout,
    ),
    (CoreSource::Run, "memory/run.omg", BundledFile::CoreRun),
    (
        CoreSource::CodeLayout,
        "hardware/code_layout.omg",
        BundledFile::CoreCodeLayout,
    ),
];

impl CoreSource {
    /// The bundled file's path relative to the core package root.
    pub const fn file(self) -> &'static str {
        match self {
            Self::Activation => "concurrency/activation.omg",
            Self::Atomic => "concurrency/atomic.omg",
            Self::Content => "memory/content.omg",
            Self::Relation => "proof/relation.omg",
            Self::FloatOperations => "float/float_operations.omg",
            Self::FloatFormat => "float/float_format.omg",
            Self::FloatMeaning => "float/float_meaning.omg",
            Self::Foundation => "proof/foundation.omg",
            Self::Layout => "memory/layout.omg",
            Self::Run => "memory/run.omg",
            Self::CodeLayout => "hardware/code_layout.omg",
        }
    }

    /// The core source bundled at `file`, if any.
    pub fn from_file(file: &str) -> Option<Self> {
        Some(match file {
            "concurrency/activation.omg" => Self::Activation,
            "concurrency/atomic.omg" => Self::Atomic,
            "memory/content.omg" => Self::Content,
            "proof/relation.omg" => Self::Relation,
            "float/float_operations.omg" => Self::FloatOperations,
            "float/float_format.omg" => Self::FloatFormat,
            "float/float_meaning.omg" => Self::FloatMeaning,
            "proof/foundation.omg" => Self::Foundation,
            "memory/layout.omg" => Self::Layout,
            "memory/run.omg" => Self::Run,
            "hardware/code_layout.omg" => Self::CodeLayout,
            _ => return None,
        })
    }
}

pub struct CoreVocabularyCatalog;

impl CoreVocabularyCatalog {
    /// Returns the catalog coordinates for `vocabulary`; grants no execution permission.
    pub fn declaration(vocabulary: CoreVocabulary) -> Option<BundledDeclaration> {
        let row = ROWS.iter().find(|row| row.vocabulary == vocabulary)?;
        Some(BundledDeclaration {
            file: Path::new(row.file),
            declaration: row.declaration,
            source: row.source,
        })
    }

    /// Matches a file path, declaration path, and bundled source check to a vocabulary item.
    pub fn match_declaration(
        file: &Path,
        declaration: &str,
        matches_source: impl Fn(BundledFile) -> bool,
    ) -> Option<CoreVocabulary> {
        let bundled = BundledFile::from_core_relative_path(file)?;
        let vocabulary = Self::classify_bundled(bundled, declaration)?;
        matches_source(bundled).then_some(vocabulary)
    }

    /// Classifies a declaration in a bundled core file already verified by source checks.
    pub fn classify_bundled(file: BundledFile, declaration: &str) -> Option<CoreVocabulary> {
        ROWS.iter()
            .find(|row| {
                row.source == file && SealedDeclaration::Exact(row.declaration).matches(declaration)
            })
            .map(|row| row.vocabulary)
    }

    /// The core source the site's file is, matching path and exact bytes.
    pub fn match_source(
        file: &Path,
        matches_source: impl Fn(BundledFile) -> bool,
    ) -> Option<CoreSource> {
        let bundled = BundledFile::from_core_relative_path(file)?;
        let core = Self::source_bundled(bundled)?;
        matches_source(bundled).then_some(core)
    }

    /// Returns the `CoreSource` for a bundled file already verified by source checks.
    pub const fn source_bundled(file: BundledFile) -> Option<CoreSource> {
        Some(match file {
            BundledFile::CoreActivation => CoreSource::Activation,
            BundledFile::CoreAtomic => CoreSource::Atomic,
            BundledFile::CoreContent => CoreSource::Content,
            BundledFile::CoreRelation => CoreSource::Relation,
            BundledFile::CoreFloatOperations => CoreSource::FloatOperations,
            BundledFile::CoreFloatFormat => CoreSource::FloatFormat,
            BundledFile::CoreFloatMeaning => CoreSource::FloatMeaning,
            BundledFile::CoreFoundation => CoreSource::Foundation,
            BundledFile::CoreLayout => CoreSource::Layout,
            BundledFile::CoreRun => CoreSource::Run,
            BundledFile::CoreCodeLayout => CoreSource::CodeLayout,
            BundledFile::CoreAccess
            | BundledFile::CoreAarch64
            | BundledFile::CoreAlphaPrimitives
            | BundledFile::CoreAssembly
            | BundledFile::CoreAssemblyModel
            | BundledFile::CoreAssemblyPackedInteger
            | BundledFile::CoreByteObservation
            | BundledFile::CoreCacheMemory
            | BundledFile::CoreCodeSegment
            | BundledFile::CoreDataSegment
            | BundledFile::CoreEquality
            | BundledFile::CoreExtent
            | BundledFile::CoreExternalBinding
            | BundledFile::CoreFilesystemAuthority
            | BundledFile::CoreFixedVec
            | BundledFile::CoreIndexing
            | BundledFile::CoreInteger
            | BundledFile::CoreInterrupt
            | BundledFile::CoreNat
            | BundledFile::CoreNaturalProjection
            | BundledFile::CoreNativeExecutionAuthority
            | BundledFile::CoreNetworkAuthority
            | BundledFile::CoreNever
            | BundledFile::CoreNumericPolicy
            | BundledFile::CorePresentationAuthority
            | BundledFile::CoreProcessAuthority
            | BundledFile::CoreProcessExit
            | BundledFile::CoreProcessExitNative
            | BundledFile::CoreProgramImage
            | BundledFile::CoreProgramLaunch
            | BundledFile::CoreProvider
            | BundledFile::CoreReflect
            | BundledFile::CoreReply
            | BundledFile::CoreRepresentation
            | BundledFile::CoreStaticInterrupt
            | BundledFile::CoreSynchronization
            | BundledFile::CoreTask
            | BundledFile::CoreTaskRegister
            | BundledFile::CoreTimeAuthority
            | BundledFile::CoreUefiHandoffTermination
            | BundledFile::CoreUnsafe
            | BundledFile::CoreWaitWake
            | BundledFile::CoreWasmPrimitives
            | BundledFile::CoreX86_64 => return None,
        })
    }
}

#[cfg(test)]
mod unsafe_atom_set_tests {
    use super::{UnsafeAtom, UnsafeAtomSet};
    use record_storage::{RecordLimits, decode, encode};
    use std::collections::BTreeSet;

    #[test]
    fn unsafe_atom_set_is_one_byte_and_wire_identical_to_btreeset() {
        assert_eq!(std::mem::size_of::<UnsafeAtomSet>(), 1);
        let atoms = [
            UnsafeAtom::ForeignCodeExecution,
            UnsafeAtom::RawMemoryRead,
            UnsafeAtom::ForeignCodeExecution,
            UnsafeAtom::BorrowMutabilityUpgrade,
        ];
        let set: UnsafeAtomSet = atoms.into_iter().collect();
        let btree: BTreeSet<UnsafeAtom> = atoms.into_iter().collect();
        assert_eq!(set.len(), 3);
        assert!(set.contains(UnsafeAtom::RawMemoryRead));
        let foreign_ref: &UnsafeAtom = &UnsafeAtom::ForeignCodeExecution;
        assert!(set.contains(foreign_ref));
        assert!(!set.contains(UnsafeAtom::RawMemoryWrite));
        assert_eq!(
            set.iter().copied().collect::<Vec<_>>(),
            btree.iter().copied().collect::<Vec<_>>()
        );

        let limits = RecordLimits::default();
        let set_bytes = encode(&set, limits).unwrap();
        let btree_bytes = encode(&btree, limits).unwrap();
        assert_eq!(set_bytes, btree_bytes);

        let restored: UnsafeAtomSet = decode(&set_bytes, limits).unwrap();
        assert_eq!(restored, set);
    }
}

#[cfg(test)]
mod tests;
