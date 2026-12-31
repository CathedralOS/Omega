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
use crate::sealed_intrinsics::{BundledDeclaration, SealedDeclaration, bundled_declarations};
use std::path::Path;

/// A core declaration that typed rules recognize by identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoreVocabulary {
    /// The owner-defined resource measure projection trait in core `measure.omg`.
    Measure,
    /// Proof algebras accepted by the bundled Measure trait.
    IntervalSet,
    Quantity,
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
    /// One of core `presentation_authority.omg`'s capability-only services.
    PresentationService(PresentationService),
    /// One of core `time_authority.omg`'s capability-only services.
    TimeService(TimeService),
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
    /// A primitive instruction-effect proposition in core `assembly_model.omg`.
    AssemblyEffect(AssemblyEffect),
    /// A native-binding vocabulary type in core `external_binding.omg`.
    ExternalBinding(ExternalBindingVocabulary),
    /// Core `integer.omg`'s integer-type metadata query or result type.
    IntegerCarrier(IntegerCarrierDeclaration),
    /// Core `integer.omg`'s checked mathematical quotient or remainder.
    IntegerMath(IntegerMathDeclaration),
    /// First-class secret data classification and explicit release declarations in core `secret.omg`.
    Secret(SecretVocabulary),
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
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_set().entries(self.iter()).finish()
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
            let index = self.index;
            self.index += 1;
            if (self.bits & (1u8 << index)) != 0 {
                return Some(&UnsafeAtom::ALL[index]);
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PresentationService {
    WindowManagement,
    SurfacePresentation,
    WindowEventObservation,
    WindowEventDispatch,
    GlobalInputObservation,
}

impl PresentationService {
    pub const ALL: [Self; 5] = [
        Self::WindowManagement,
        Self::SurfacePresentation,
        Self::WindowEventObservation,
        Self::WindowEventDispatch,
        Self::GlobalInputObservation,
    ];
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TimeService {
    ClockObservation,
    ExecutionDelay,
}

impl TimeService {
    pub const ALL: [Self; 2] = [Self::ClockObservation, Self::ExecutionDelay];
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

/// First-class secret data declarations recognized by identity in `core/secret.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SecretVocabulary {
    Secrecy,
    Classified,
    Secret,
    Declassification,
}

struct CoreVocabularyRow {
    file: &'static str, // Must match `source.core_relative_path()` (verified in `tests.rs`).
    declaration: &'static str, // Exact package-relative declaration path inside `file`.
    source: BundledFile,
    vocabulary: CoreVocabulary,
}

const ROWS: &[CoreVocabularyRow] = bundled_declarations! {
    CoreVocabularyRow, vocabulary;
    CoreMeasure("memory/measure.omg") {
        "Measure" => CoreVocabulary::Measure,
    }
    CoreNumericPolicy("numeric/numeric_policy.omg") {
        "Wrapping" => CoreVocabulary::WrappingPolicy,
        "Saturating" => CoreVocabulary::SaturatingPolicy,
        "Trapping" => CoreVocabulary::TrappingPolicy,
    }
    CoreMeasure("memory/measure.omg") {
        "IntervalSet" => CoreVocabulary::IntervalSet,
        "Quantity" => CoreVocabulary::Quantity,
    }
    CoreNat("math/nat.omg") {
        "Nat" => CoreVocabulary::ProofNatural,
        "add" => CoreVocabulary::NaturalAddition,
        "mul" => CoreVocabulary::NaturalMultiplication,
    }
    CoreNaturalProjection("math/natural_projection.omg") {
        "one" => CoreVocabulary::NaturalOne,
        "from_u64" => CoreVocabulary::NaturalFromU64,
        "from_u128" => CoreVocabulary::NaturalFromU128,
    }
    CoreNat("math/nat.omg") {
        "succ_of_sub_between" => CoreVocabulary::NaturalFuelBound,
        "not_succ_le_self" => CoreVocabulary::NaturalFuelGuard,
        "not_succ_le_zero" => CoreVocabulary::NaturalFuelExhausted,
        "le_of_succ_le_succ" => CoreVocabulary::NaturalFuelStep,
        "sub_self" => CoreVocabulary::NaturalSubSelf,
        "not_lt_of_le_zero" => CoreVocabulary::NaturalFuelInductionExhausted,
        "le_of_lt_of_sub_between" => CoreVocabulary::NaturalFuelInductionStep,
    }
    CoreNativeExecutionAuthority("authority/native_execution_authority.omg") {
        "NativeImageLoad" => CoreVocabulary::NativeImageLoadService,
    }
    CoreUnsafe("memory/unsafe.omg") {
        "Unsafe" => CoreVocabulary::UnsafeService,
        UnsafeAtom::RawMemoryRead.name() => CoreVocabulary::UnsafeAtom(UnsafeAtom::RawMemoryRead),
        UnsafeAtom::RawMemoryWrite.name() => CoreVocabulary::UnsafeAtom(UnsafeAtom::RawMemoryWrite),
        UnsafeAtom::BorrowMutabilityUpgrade.name() =>
            CoreVocabulary::UnsafeAtom(UnsafeAtom::BorrowMutabilityUpgrade),
        UnsafeAtom::ForeignCodeExecution.name() =>
            CoreVocabulary::UnsafeAtom(UnsafeAtom::ForeignCodeExecution),
    }
    CoreNetworkAuthority("authority/network_authority.omg") {
        "Network" => CoreVocabulary::NetworkService(NetworkService::Network),
        "NetworkResolveName" => CoreVocabulary::NetworkService(NetworkService::ResolveName),
        "NetworkInitiateContact" => CoreVocabulary::NetworkService(NetworkService::InitiateContact),
        "NetworkServe" => CoreVocabulary::NetworkService(NetworkService::Serve),
        "NetworkSend" => CoreVocabulary::NetworkService(NetworkService::Send),
        "NetworkReceive" => CoreVocabulary::NetworkService(NetworkService::Receive),
    }
    CoreFilesystemAuthority("authority/filesystem_authority.omg") {
        "FilesystemContentRead" =>
            CoreVocabulary::FilesystemService(FilesystemService::ContentRead),
        "FilesystemContentWrite" =>
            CoreVocabulary::FilesystemService(FilesystemService::ContentWrite),
        "FilesystemMetadataQuery" =>
            CoreVocabulary::FilesystemService(FilesystemService::MetadataQuery),
        "FilesystemMetadataMutation" =>
            CoreVocabulary::FilesystemService(FilesystemService::MetadataMutation),
        "DirectoryEnumeration" =>
            CoreVocabulary::FilesystemService(FilesystemService::DirectoryEnumeration),
        "FilesystemNamespaceMutation" =>
            CoreVocabulary::FilesystemService(FilesystemService::NamespaceMutation),
    }
    CorePresentationAuthority("authority/presentation_authority.omg") {
        "WindowManagement" =>
            CoreVocabulary::PresentationService(PresentationService::WindowManagement),
        "SurfacePresentation" =>
            CoreVocabulary::PresentationService(PresentationService::SurfacePresentation),
        "WindowEventObservation" =>
            CoreVocabulary::PresentationService(PresentationService::WindowEventObservation),
        "WindowEventDispatch" =>
            CoreVocabulary::PresentationService(PresentationService::WindowEventDispatch),
        "GlobalInputObservation" =>
            CoreVocabulary::PresentationService(PresentationService::GlobalInputObservation),
    }
    CoreTimeAuthority("authority/time_authority.omg") {
        "ClockObservation" => CoreVocabulary::TimeService(TimeService::ClockObservation),
        "ExecutionDelay" => CoreVocabulary::TimeService(TimeService::ExecutionDelay),
    }
    CoreFloatOperations("float/float_operations.omg") {
        "FloatClass" => CoreVocabulary::FloatClass,
    }
    CoreFloatMeaning("float/float_meaning.omg") {
        "FloatMeaning" => CoreVocabulary::FloatMeaning,
    }
    CoreFloatFormat("float/float_format.omg") {
        "FloatFormat" => CoreVocabulary::FloatFormat,
        "FloatFormat::BINARY32" => CoreVocabulary::FloatBinary32,
        "FloatFormat::BINARY64" => CoreVocabulary::FloatBinary64,
    }
    CoreNever("types/never.omg") {
        "Never" => CoreVocabulary::Never,
    }
    CoreRepresentation("memory/representation.omg") {
        "OpaqueRepresentation" => CoreVocabulary::OpaqueRepresentation,
    }
    CoreLayout("memory/layout.omg") {
        "PrivateCallbackSlot" => CoreVocabulary::PrivateCallbackSlot,
        "AccessCustody" => CoreVocabulary::AccessCustody,
        "Layout::plan" => CoreVocabulary::FixedLayoutPlan,
        "AccessPolicy" => CoreVocabulary::AccessPolicy,
        "AccessPolicy::plan" => CoreVocabulary::AccessPolicyPlan,
        "AccessPlan" => CoreVocabulary::AccessPlan,
    }
    CoreAssembly("hardware/assembly.omg") {
        "InterruptControl" => CoreVocabulary::InterruptControlService,
        "RootMemoryAccess" => CoreVocabulary::RootMemoryAccessService,
    }
    CoreInterrupt("hardware/interrupt.omg") {
        "InterruptEntry" => CoreVocabulary::InterruptEntryService,
    }
    CoreProcessAuthority("authority/process_authority.omg") {
        "StandardInput" => CoreVocabulary::StandardInputService,
        "StandardOutput" => CoreVocabulary::StandardOutputService,
        "StandardError" => CoreVocabulary::StandardErrorService,
        "ProcessArguments" => CoreVocabulary::ProcessArgumentsService,
    }
    CoreProcessExit("process/process_exit.omg") {
        "ProcessExit" => CoreVocabulary::ProcessExitService,
    }
    CoreWaitWake("concurrency/wait_wake.omg") {
        "WaitWake" => CoreVocabulary::WaitWakeService,
    }
    CoreAssembly("hardware/assembly.omg") {
        "MachineControl" => CoreVocabulary::MachineControlService,
        "PortIo" => CoreVocabulary::PortIoService,
    }
    CoreCodeSegment("hardware/code_segment.omg") {
        "reload_code_segment" =>
            CoreVocabulary::SegmentSelector(SegmentSelectorOperation::ReloadCode),
        "read_code_selector" => CoreVocabulary::SegmentSelector(SegmentSelectorOperation::ReadCode),
    }
    CoreDataSegment("hardware/data_segment.omg") {
        "reload_data_segments" =>
            CoreVocabulary::SegmentSelector(SegmentSelectorOperation::ReloadData),
        "read_data_selector" => CoreVocabulary::SegmentSelector(SegmentSelectorOperation::ReadData),
        "read_extra_selector" =>
            CoreVocabulary::SegmentSelector(SegmentSelectorOperation::ReadExtra),
        "read_stack_selector" =>
            CoreVocabulary::SegmentSelector(SegmentSelectorOperation::ReadStack),
        "read_fs_selector" => CoreVocabulary::SegmentSelector(SegmentSelectorOperation::ReadFs),
        "read_gs_selector" => CoreVocabulary::SegmentSelector(SegmentSelectorOperation::ReadGs),
    }
    CoreTaskRegister("hardware/task_register.omg") {
        "activate_task_register" => CoreVocabulary::TaskRegister(TaskRegisterOperation::Activate),
        "read_task_register" => CoreVocabulary::TaskRegister(TaskRegisterOperation::Read),
    }
    CoreInterrupt("hardware/interrupt.omg") {
        "InterruptAcknowledgement" => CoreVocabulary::InterruptAcknowledgement,
        "InterruptAcknowledgement::Pending" => CoreVocabulary::InterruptAcknowledgementPending,
        "InterruptAcknowledgementCompletion" => CoreVocabulary::InterruptAcknowledgementCompletion,
        "InterruptAcknowledgementCompletion::complete" =>
            CoreVocabulary::InterruptAcknowledgementCompletionComplete,
    }
    CoreStaticInterrupt("hardware/static_interrupt.omg") {
        "StaticInterruptCompletionPermit" => CoreVocabulary::StaticInterruptCompletionPermit,
    }
    CoreReflect("types/reflect.omg") {
        "schema" => CoreVocabulary::Reflection(ReflectionDeclaration::Schema),
        "fields" => CoreVocabulary::Reflection(ReflectionDeclaration::Fields),
        "FieldCollection" => CoreVocabulary::Reflection(ReflectionDeclaration::FieldCollection),
    }
    CoreInteger("numeric/integer.omg") {
        "carrier" => CoreVocabulary::IntegerCarrier(IntegerCarrierDeclaration::Query),
        "Carrier" => CoreVocabulary::IntegerCarrier(IntegerCarrierDeclaration::Carrier),
        "bounds" => CoreVocabulary::IntegerCarrier(IntegerCarrierDeclaration::BoundsQuery),
        "Bounds" => CoreVocabulary::IntegerCarrier(IntegerCarrierDeclaration::Bounds),
        "quotient" => CoreVocabulary::IntegerMath(IntegerMathDeclaration::Quotient),
        "remainder" => CoreVocabulary::IntegerMath(IntegerMathDeclaration::Remainder),
    }
    CoreReflect("types/reflect.omg") {
        "TypeSchema" => CoreVocabulary::Reflection(ReflectionDeclaration::TypeSchema),
        "callable" => CoreVocabulary::Reflection(ReflectionDeclaration::Callable),
        "case_of" => CoreVocabulary::Reflection(ReflectionDeclaration::CaseOf),
        "field" => CoreVocabulary::Reflection(ReflectionDeclaration::Field),
        "parameter" => CoreVocabulary::Reflection(ReflectionDeclaration::Parameter),
        "ParameterInfo" => CoreVocabulary::Reflection(ReflectionDeclaration::ParameterInfo),
        "CallableInfo" => CoreVocabulary::Reflection(ReflectionDeclaration::CallableInfo),
        "CaseInfo" => CoreVocabulary::Reflection(ReflectionDeclaration::CaseInfo),
        "FieldInfo" => CoreVocabulary::Reflection(ReflectionDeclaration::FieldInfo),
        "visit_runtime_fields" =>
            CoreVocabulary::Reflection(ReflectionDeclaration::VisitRuntimeFields),
        "visit_runtime_fields_mut" =>
            CoreVocabulary::Reflection(ReflectionDeclaration::VisitRuntimeFieldsMut),
        "inspect_record_fields" =>
            CoreVocabulary::Reflection(ReflectionDeclaration::InspectRecordFields),
        "visit_active_fields" =>
            CoreVocabulary::Reflection(ReflectionDeclaration::VisitActiveFields),
        "visit_active_fields_mut" =>
            CoreVocabulary::Reflection(ReflectionDeclaration::VisitActiveFieldsMut),
    }
    CoreAssemblyModel("hardware/assembly_model.omg") {
        "port_written" => CoreVocabulary::AssemblyEffect(AssemblyEffect::PortWritten),
        "model_specific_written" =>
            CoreVocabulary::AssemblyEffect(AssemblyEffect::ModelSpecificWritten),
        "atomic_release_written" =>
            CoreVocabulary::AssemblyEffect(AssemblyEffect::AtomicReleaseWritten),
    }
    CoreExternalBinding("process/external_binding.omg") {
        "FunctionFieldBinding" =>
            CoreVocabulary::ExternalBinding(ExternalBindingVocabulary::FunctionFieldBinding),
        "ForeignBinding" =>
            CoreVocabulary::ExternalBinding(ExternalBindingVocabulary::ForeignBinding),
        "DllImport" => CoreVocabulary::ExternalBinding(ExternalBindingVocabulary::DllImport),
        "ForeignExport" =>
            CoreVocabulary::ExternalBinding(ExternalBindingVocabulary::ForeignExport),
    }
    CoreSecret("secret.omg") {
        "Secrecy" => CoreVocabulary::Secret(SecretVocabulary::Secrecy),
        "Classified" => CoreVocabulary::Secret(SecretVocabulary::Classified),
        "Secret" => CoreVocabulary::Secret(SecretVocabulary::Secret),
        "Declassification" => CoreVocabulary::Secret(SecretVocabulary::Declassification),
    }
};

// Bundled core files whose declarations checking recognizes by their own
// hermetic identity rather than a per-declaration row: the consumer still
// compares the exact identity, and this enum certifies only that the symbol
// came from this exact bundled file behind the toolchain-origin gate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoreSource {
    Activation,
    Measure,
    Atomic,
    Relation,
    FloatOperations,
    FloatFormat,
    FloatMeaning,
    Layout,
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
        CoreSource::Measure,
        "memory/measure.omg",
        BundledFile::CoreMeasure,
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
            Self::Measure => "memory/measure.omg",
            Self::Relation => "proof/relation.omg",
            Self::FloatOperations => "float/float_operations.omg",
            Self::FloatFormat => "float/float_format.omg",
            Self::FloatMeaning => "float/float_meaning.omg",
            Self::Foundation => "proof/foundation.omg",
            Self::Layout => "memory/layout.omg",
            Self::CodeLayout => "hardware/code_layout.omg",
        }
    }

    /// The core source bundled at `file`, if any.
    pub fn from_file(file: &str) -> Option<Self> {
        Some(match file {
            "concurrency/activation.omg" => Self::Activation,
            "concurrency/atomic.omg" => Self::Atomic,
            "memory/measure.omg" => Self::Measure,
            "proof/relation.omg" => Self::Relation,
            "float/float_operations.omg" => Self::FloatOperations,
            "float/float_format.omg" => Self::FloatFormat,
            "float/float_meaning.omg" => Self::FloatMeaning,
            "proof/foundation.omg" => Self::Foundation,
            "memory/layout.omg" => Self::Layout,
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
            BundledFile::CoreMeasure => CoreSource::Measure,
            BundledFile::CoreRelation => CoreSource::Relation,
            BundledFile::CoreFloatOperations => CoreSource::FloatOperations,
            BundledFile::CoreFloatFormat => CoreSource::FloatFormat,
            BundledFile::CoreFloatMeaning => CoreSource::FloatMeaning,
            BundledFile::CoreFoundation => CoreSource::Foundation,
            BundledFile::CoreLayout => CoreSource::Layout,
            BundledFile::CoreCodeLayout => CoreSource::CodeLayout,
            BundledFile::CoreAccess
            | BundledFile::CoreAarch64
            | BundledFile::CoreAlphaPrimitives
            | BundledFile::CoreAssembly
            | BundledFile::CoreAssemblyModel
            | BundledFile::CoreAssemblyPackedInteger
            | BundledFile::CoreBacking
            | BundledFile::CoreByteObservation
            | BundledFile::CoreCacheMemory
            | BundledFile::CoreCodeSegment
            | BundledFile::CoreDataSegment
            | BundledFile::CoreEquality
            | BundledFile::CoreExternalBinding
            | BundledFile::CoreFilesystemAuthority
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
            | BundledFile::CoreRegion
            | BundledFile::CoreEach
            | BundledFile::CoreReply
            | BundledFile::CoreRepresentation
            | BundledFile::CoreResident
            | BundledFile::CoreSecret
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
