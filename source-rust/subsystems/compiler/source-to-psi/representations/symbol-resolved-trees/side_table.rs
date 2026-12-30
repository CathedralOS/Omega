// Stage 02 symbol side-table over frozen `SyntaxTrees`, pairing dense
// per-node symbol bindings with sparse resolution tables and cold refusal
// diagnostics without copying or mutating any syntax nodes.
//
// `ResolvedSyntaxProgram` moves a frozen `SyntaxTrees` alongside a
// `DenseSyntaxIndex` and a `ResolvedSideTable`. Every expression, type
// reference, item, and local-binding statement gets a flat `u32` slot in
// `DenseSentinelTable` where `0` (`SymbolId::NONE`) means unbound and nonzero
// values are 1-based `SymbolId`s. Call routes use a dense position column.
// SparseKeyIndex owns the rows and derived buckets for sparse facts. Only
// rows are serialized. Decoding reconstructs buckets in declaration order.
// Sorted tables (`variant_owners`, `intrinsics`, `attached_owners`,
// `domain_names`, `imported_symbol_bindings`, `imported_machine_summaries`)
// use binary search directly with no auxiliary index.
//
// Scope boundary: this module owns Stage 02 resolution facts and fail-closed
// refusal records only. It never mutates the frozen AST, never performs type
// checking, and defers diagnostic string formatting to `#[cold]` helpers so
// clean compilations pay zero allocation for error messages.
//
// Provenance: mirrors the Omega-written side-table layout in
// `source/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table/resolved_syntax_side_table.omg`.
// Unit tests live in `side_table/tests.rs`.

use language_core::build_operations::BuildOperation;
use source_text::{SourceId, SourceSpan};
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::item::{ItemHandle, StateSignatureHandle};
use syntax_trees::statement::StatementHandle;
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::{DenseSentinelTable, DenseSyntaxIndex, SyntaxTableCounts, SyntaxTrees};

/// One-based positions keyed by dense syntax slot. Keep insertion order for
/// lowering and update the index and rows together, including after decoding.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CallRoutes {
    positions: Vec<u32>,
    rows: Vec<CallRouteEntry>,
}
impl CallRoutes {
    fn lookup(&self, slot: u32) -> Option<&CallRouteEntry> {
        let position = self.positions.get(slot as usize)?.checked_sub(1)?;
        Some(&self.rows[position as usize])
    }

    fn record(&mut self, entry: CallRouteEntry) {
        let slot = entry.expression_slot as usize;
        if slot >= self.positions.len() {
            self.positions
                .resize(slot.checked_add(1).expect("expression slot fits usize"), 0);
        }
        let position = &mut self.positions[slot];
        if *position == 0 {
            *position = u32::try_from(self.rows.len() + 1).expect("expression row count fits u32");
            self.rows.push(entry);
        } else {
            self.rows[(*position - 1) as usize] = entry;
        }
    }
}
impl std::ops::Deref for CallRoutes {
    type Target = [CallRouteEntry];
    fn deref(&self) -> &Self::Target {
        &self.rows
    }
}
impl<'rows> IntoIterator for &'rows CallRoutes {
    type Item = &'rows CallRouteEntry;
    type IntoIter = std::slice::Iter<'rows, CallRouteEntry>;
    fn into_iter(self) -> Self::IntoIter {
        self.rows.iter()
    }
}

impl IntoIterator for CallRoutes {
    type Item = CallRouteEntry;
    type IntoIter = std::vec::IntoIter<CallRouteEntry>;
    fn into_iter(self) -> Self::IntoIter {
        self.rows.into_iter()
    }
}

impl record_storage::Record for CallRoutes {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.rows.write(output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let rows = Vec::<CallRouteEntry>::read(input)?;
        let count = rows
            .iter()
            .map(|row| u64::from(row.expression_slot) + 1)
            .max()
            .unwrap_or(0);
        let bytes = usize::try_from(count * 4)
            .map_err(|_| input.error("call route positions exceed address space"))?;
        input.allocate(bytes)?;
        let mut positions = vec![0; bytes / 4];
        for (index, row) in rows.iter().enumerate() {
            let position = &mut positions[row.expression_slot as usize];
            if *position != 0 {
                return Err(input.error("duplicate call route slot"));
            }
            *position =
                u32::try_from(index + 1).map_err(|_| input.error("too many call routes"))?;
        }
        Ok(Self { positions, rows })
    }
}

#[cfg(test)]
mod tests;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResolvedProductLocator<'text> {
    pub source: Option<SourceId>,
    pub declaration: &'text str,
}

impl<'text> ResolvedProductLocator<'text> {
    pub fn names(self, source: SourceId, name: &str) -> bool {
        self.source.is_none_or(|selected| selected == source) && self.declaration == name
    }

    pub fn member(self) -> Option<(Self, &'text str)> {
        let (owner, member) =
            semantic_vocabulary::SourceLocator::parse(self.declaration)?.member()?;
        Some((
            Self {
                declaration: owner.declaration,
                ..self
            },
            member,
        ))
    }
}

impl ResolvedSideTable {
    /// Decode the authored Build operand at the source boundary. A missing or
    /// ambiguous file alias never falls back to an unqualified declaration.
    pub fn product_path<'text>(
        &self,
        importer: SourceId,
        path: &'text str,
    ) -> Option<ResolvedProductLocator<'text>> {
        let parsed = semantic_vocabulary::SourceLocator::parse(path)?;
        let source = if let Some(alias) = parsed.alias {
            let mut sources = self
                .product_aliases
                .iter()
                .filter(|row| row.0 == importer && row.1.as_ref() == alias)
                .map(|row| row.2);
            let source = sources.next()?;
            if sources.any(|other| other != source) {
                return None;
            }
            Some(source)
        } else {
            None
        };
        Some(ResolvedProductLocator {
            source,
            declaration: parsed.declaration,
        })
    }
}

/// Dense 1-based symbol identifier (`0` is reserved as [`Self::NONE`] in sentinel tables).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct SymbolId(u32);

/// Result of looking up a non-`use` root item by its dense Stage 02 [`SymbolId`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RootItemLookup {
    Absent,
    Unique(ItemHandle),
    Ambiguous,
}

impl SymbolId {
    /// Sentinel value marking an unbound or absent symbol in dense tables.
    pub const NONE: u32 = DenseSentinelTable::NONE;

    /// Canonical root namespace symbol (`1`, matching `ROOT_SYMBOL` in Omega).
    pub const ROOT: Self = Self(1);

    /// Wraps a raw 1-based symbol ID, returning `None` for `0` (`NONE`).
    #[inline]
    pub const fn new(raw: u32) -> Option<Self> {
        if raw == Self::NONE {
            None
        } else {
            Some(Self(raw))
        }
    }

    /// Converts a 0-based symbol table slot into its 1-based [`SymbolId`].
    #[inline]
    pub fn from_zero_based(slot_index: usize) -> Self {
        let one_based = u32::try_from(slot_index)
            .ok()
            .and_then(|value| value.checked_add(1))
            .expect("symbol id exceeds u32");
        Self(one_based)
    }

    /// Raw nonzero 1-based `u32` representation.
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Zero-based table slot index (`raw - 1`).
    #[inline]
    pub const fn zero_based_index(self) -> usize {
        (self.0 - 1) as usize
    }
}

/// An operation whose static receiver resolved to the installed Build declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BuildCall {
    Bind,
    Service,
    SelectProvider,
    BindNative,
    ExportNative,
    SelectRepresentation,
    AcceptBoundary,
    ExcludeService,
    ExcludeCrash,
    ExcludePhysicalAuthority,
    EnableUnsafe,
    RequireWireCompatibility,
    AuditService,
    AwaitProvider,
    ExportProvider,
    Unsupported,
}

impl BuildCall {
    pub fn from_member(name: &str) -> Option<Self> {
        Some(match name {
            "bind" => Self::Bind,
            "service" => Self::Service,
            "select_provider" => Self::SelectProvider,
            "bind_native" => Self::BindNative,
            "export_native" => Self::ExportNative,
            "select_representation" => Self::SelectRepresentation,
            "accept_boundary" => Self::AcceptBoundary,
            "exclude_service" => Self::ExcludeService,
            "exclude_crash" => Self::ExcludeCrash,
            "exclude_physical_authority" => Self::ExcludePhysicalAuthority,
            "enable_unsafe" => Self::EnableUnsafe,
            "require_wire_compatibility" => Self::RequireWireCompatibility,
            "audit_service" => Self::AuditService,
            "await_provider" => Self::AwaitProvider,
            "export_provider" => Self::ExportProvider,
            _ => return None,
        })
    }

    pub const fn selection(self) -> Option<BuildOperation> {
        match self {
            Self::SelectProvider => Some(BuildOperation::ProviderSelection),
            Self::BindNative => Some(BuildOperation::NativeBinding),
            Self::ExportNative => Some(BuildOperation::NativeExport),
            Self::Service => Some(BuildOperation::ServiceDescription),
            Self::SelectRepresentation => Some(BuildOperation::RepresentationSelection),
            Self::ExcludeService => Some(BuildOperation::ServiceExclusion),
            Self::AuditService => Some(BuildOperation::ServiceAudit),
            Self::AcceptBoundary => Some(BuildOperation::BoundaryAcceptance),
            Self::EnableUnsafe => Some(BuildOperation::EnableUnsafe),
            Self::RequireWireCompatibility => Some(BuildOperation::WireCompatibilityRequest),
            Self::AwaitProvider => Some(BuildOperation::ProviderReadiness),
            Self::ExportProvider => Some(BuildOperation::ProviderExport),
            Self::Bind
            | Self::ExcludeCrash
            | Self::ExcludePhysicalAuthority
            | Self::Unsupported => None,
        }
    }
}

// @Volatile: discriminants mirror `CALL_*` in `resolved_syntax_side_table.omg`.
/// Dispatch route kind for a call expression (mirrors `CALL_*` in `resolved_syntax_side_table.omg`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
#[repr(u8)]
pub enum CallRouteKind {
    #[default]
    Ordinary = 0,
    PublicOnly = 1,
    RootPath = 2,
    RootDescription = 3,
    Product = 4,
    /// The installed Build operation selected by an authenticated declaration.
    InstalledBuild(BuildOperation),
    DesignatedBuild(BuildCall),
    /// A sealed CPU query with a resolved case of the corresponding hardware module.
    CpuSupports(language_core::cpu_features::CpuFeature),
    /// A root layout builtin selected after lexical and overload resolution.
    DataLayout(language_core::data_layout_queries::DataLayoutQueryKind),
    Requires,
    Ensures,
    Holds,
    ParameterMember(SymbolId),
}

/// Call dispatch route recorded for a call expression on a frozen syntax page.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct CallRoute {
    pub kind: CallRouteKind,
    pub operation: u8,
}

impl CallRoute {
    /// Returns `true` when this route designates a Build/Product selection operation.
    #[inline]
    pub const fn is_selection(self) -> bool {
        matches!(
            self.kind,
            CallRouteKind::RootPath | CallRouteKind::RootDescription | CallRouteKind::Product
        )
    }
}

/// Sparse call-route entry keyed by dense expression slot (`0..expression_count`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct CallRouteEntry {
    pub expression_slot: u32,
    pub route: CallRoute,
}

/// Domain attached to one authored constraint in a constrained type occurrence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
struct ConstraintDomain {
    type_slot: u32,
    ordinal: u32,
    symbol: SymbolId,
}

impl SparseRow for ConstraintDomain {
    type Key = (u32, u32);
    fn key(&self) -> (u32, u32) {
        (self.type_slot, self.ordinal)
    }

    fn hash((type_slot, ordinal): (u32, u32)) -> usize {
        mix_u64(u64::from(type_slot) << 32 | u64::from(ordinal)) as usize
    }
}

/// Selected file import alias scoped privately to its importing source unit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct FileAliasEntry {
    pub importer_source: SourceId,
    pub alias_name: u32,
    pub target_scope: SymbolId,
    pub same_instance: bool,
}

/// Overload group metadata for free machines declared in the same file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct MachineOverloadEntry {
    pub machine_symbol: SymbolId,
    pub free: bool,
    pub group: SymbolId,
    pub first_parameter_slot: u32,
}

// @Volatile: discriminants mirror `REFUSAL_*` in `resolved_syntax_side_table.omg`.
/// Fail-closed Stage 02 resolution refusal kinds (mirrors `REFUSAL_*` in Omega).
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
#[repr(u8)]
pub enum ResolveRefusalKind {
    DuplicateDeclaration = 1,
    UndeclaredType = 2,
    UndeclaredIdentifier = 3,
    AmbiguousName = 4,
    Capacity = 5,
    InvalidHandle = 6,
    DepthLimit = 7,
    BindingNameConflict = 8,
    DuplicateParameter = 9,
    AmbiguousMembership = 10,
    DuplicateMember = 11,
    UnsupportedMathematics = 12,
    InvalidConstructorApplication = 13,
    DataOwnedMachine = 14,
    ConformanceArgumentCountMismatch = 15,
    InvalidDomainAccessPolicy = 16,
    InvalidRootBinding = 17,
    InvalidComputedMeasure = 18,
    InvalidCompilerMachineDeclaration = 19,
    InvalidImportedInterface = 20,
    PrivateInterface = 21,
}

/// Strongly-typed public declaration kind projected from a verified Section 6
/// `.psi` (`PSISUM\0\0`) interface summary into Stage 02.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
#[repr(u8)]
pub enum ImportedDeclarationKind {
    Data = 1,
    Machine = 2,
    Trait = 3,
    Conformance = 4,
    Domain = 5,
    Const = 6,
    Proposition = 7,
}

/// One verified public declaration row from an upstream Section 6 `.psi` interface summary.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ImportedPublicDeclaration {
    pub decl_id: u64,
    pub kind: ImportedDeclarationKind,
    pub name: Box<str>,
    pub flags: u32,
    pub abi_hash: u64,
}

/// Verified 64-byte `MachineSummary` fields plus per-machine `content_sha256` projected
/// from an admitted Section 6 `.psi` (`PSISUM\0\0` / `PSIALN\0\0`) artifact.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ImportedMachineSummary {
    pub decl_id: u64,
    pub reaches_mask: u64,
    pub write_frame: u64,
    pub ret_lo: i64,
    pub ret_hi: i64,
    pub abi_hash: u64,
    pub crashes_mask: u32,
    pub flags: u32,
    pub frame_bytes: u32,
    pub code_offset: u32,
    pub content_sha256: [u8; 32],
}

/// Verified upstream package interface summary admitted for O(interface size) Stage 02
/// resolution without lexing, parsing, or body-resolving upstream source files.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ImportedInterfaceSummary {
    pub package_name: Box<str>,
    pub program_fingerprint: [u8; 32],
    pub abi_hash: [u8; 32],
    pub content_sha256: [u8; 32],
    pub declarations: Vec<ImportedPublicDeclaration>,
    pub machines: Vec<ImportedMachineSummary>,
}

/// Stage 02 symbol binding linking an allocated [`SymbolId`] to an imported Section 6
/// public declaration row.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct ImportedSymbolBinding {
    pub symbol: SymbolId,
    pub interface_index: u32,
    pub decl_id: u64,
    pub kind: ImportedDeclarationKind,
    pub abi_hash: u64,
}

/// Stage 02 binding linking an allocated [`SymbolId`] to its verified upstream
/// 64-byte [`ImportedMachineSummary`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct ResolvedImportedMachine {
    pub symbol: SymbolId,
    pub interface_index: u32,
    pub summary: ImportedMachineSummary,
}

/// The written name and its enclosing declaration survive the resolver's
/// temporary name pool as handles into the same frozen syntax.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum TypeLookup {
    Call(Option<ItemHandle>),
    ValueLookup(Option<ItemHandle>),
    Reference {
        reference: TypeReferenceHandle,
        declaration: ItemHandle,
    },
    PrivateInterface(ItemHandle),
    PrivateData(ItemHandle),
    ConformancePrivateInterface {
        conformance: ItemHandle,
        member_ordinal: u32,
        declaration: ItemHandle,
    },
    ConformanceTrait(ItemHandle),
    ConformanceSelection {
        conformance: ItemHandle,
        ordinal: u32,
    },
    CaseConstructorArguments,
    CapturedRuntimeBinding(ExpressionHandle),
    DuplicateLocal(syntax_trees::statement::StatementHandle),
    StaticValueShadow(syntax_trees::statement::StatementHandle),
    ImplementationOperation(ExpressionHandle),
    DataMember(ExpressionHandle),
    SomeOpeningSlot,
    BuiltinSomeOpening(TypeReferenceHandle),
    DuplicateConformanceAlias(ItemHandle),
    AmbiguousStaticCallOwner(ExpressionHandle),
}

/// Structured Stage 02 resolution refusal anchored to an authored source span.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct ResolveRefusal {
    pub kind: ResolveRefusalKind,
    pub span: SourceSpan,
    pub existing_symbol: Option<SymbolId>,
    pub related_symbol: Option<SymbolId>,
    pub type_lookup: Option<TypeLookup>,
}

/// Sparse rows with an open-addressed index. Zero denotes an empty bucket.
#[derive(Debug, Clone)]
pub struct SparseKeyIndex<T> {
    rows: Vec<T>,
    buckets: Vec<u32>,
}

impl<T> Default for SparseKeyIndex<T> {
    fn default() -> Self {
        Self {
            rows: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<T: PartialEq> PartialEq for SparseKeyIndex<T> {
    fn eq(&self, other: &Self) -> bool {
        self.rows == other.rows
    }
}

impl<T> std::ops::Deref for SparseKeyIndex<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.rows
    }
}

impl<'rows, T> IntoIterator for &'rows SparseKeyIndex<T> {
    type Item = &'rows T;
    type IntoIter = std::slice::Iter<'rows, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.rows.iter()
    }
}

/// The same key and hash drive recording, decoding and lookup.
pub trait SparseRow {
    type Key: Copy + Eq;
    fn key(&self) -> Self::Key;
    fn hash(key: Self::Key) -> usize;
}

impl SparseRow for FileAliasEntry {
    type Key = (usize, u32);
    fn key(&self) -> Self::Key {
        (self.importer_source.0, self.alias_name)
    }
    fn hash(key: Self::Key) -> usize {
        hash_file_alias_key(key)
    }
}

impl SparseRow for MachineOverloadEntry {
    type Key = u32;
    fn key(&self) -> u32 {
        self.machine_symbol.raw()
    }
    fn hash(key: u32) -> usize {
        hash_u32_key(key)
    }
}

impl SparseRow for (SourceSpan, StaticDescriptor) {
    type Key = SourceSpan;
    fn key(&self) -> SourceSpan {
        self.0
    }
    fn hash(key: SourceSpan) -> usize {
        hash_argument_span(key)
    }
}

impl SparseRow for (SourceSpan, SymbolId) {
    type Key = SourceSpan;
    fn key(&self) -> SourceSpan {
        self.0
    }
    fn hash(key: SourceSpan) -> usize {
        hash_source_span(key)
    }
}

impl SparseRow for (u64, SymbolId) {
    type Key = u64;
    fn key(&self) -> u64 {
        self.0
    }
    fn hash(key: u64) -> usize {
        mix_u64(key) as usize
    }
}

#[inline]
fn mix_u64(mut value: u64) -> u64 {
    value = value.wrapping_add(0x9e37_79b9_7f4a_7c15);
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

#[inline]
fn hash_u32_key(key: u32) -> usize {
    mix_u64(u64::from(key)) as usize
}

#[inline]
fn hash_file_alias_key(key: (usize, u32)) -> usize {
    mix_u64(mix_u64(key.0 as u64) ^ u64::from(key.1)) as usize
}

#[inline]
fn hash_argument_span(span: SourceSpan) -> usize {
    mix_u64(mix_u64(span.source_id.0 as u64) ^ span.span.start as u64) as usize
}

impl<T: SparseRow + record_storage::Record> record_storage::Record for SparseKeyIndex<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.rows.write(output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let rows = Vec::<T>::read(input)?;
        let mut table = Self {
            rows,
            buckets: Vec::new(),
        };
        if !table.is_empty() {
            let capacity = table
                .len()
                .checked_mul(2)
                .and_then(usize::checked_next_power_of_two)
                .ok_or_else(|| input.error("sparse index exceeds address space"))?
                .max(32);
            input.allocate(
                capacity
                    .checked_mul(size_of::<u32>())
                    .ok_or_else(|| input.error("sparse buckets exceed address space"))?,
            )?;
            table.rebuild(capacity);
        }
        Ok(table)
    }
}

impl<T: SparseRow> SparseKeyIndex<T> {
    fn rebuild(&mut self, capacity: usize) {
        self.buckets.clear();
        self.buckets.resize(capacity, 0);
        let mask = capacity - 1;
        for (position, row) in self.rows.iter().enumerate() {
            let mut bucket = T::hash(row.key()) & mask;
            while self.buckets[bucket] != 0 {
                bucket = (bucket + 1) & mask;
            }
            self.buckets[bucket] = u32::try_from(position + 1).expect("sparse row exceeds u32");
        }
    }

    fn find(&self, key: T::Key) -> Option<usize> {
        self.find_matching(key, |_| true)
    }

    fn find_matching(&self, key: T::Key, mut predicate: impl FnMut(&T) -> bool) -> Option<usize> {
        let mask = self.buckets.len().checked_sub(1)?;
        let mut bucket = T::hash(key) & mask;
        loop {
            let position = self.buckets[bucket].checked_sub(1)? as usize;
            let row = &self.rows[position];
            if row.key() == key && predicate(row) {
                return Some(position);
            }
            bucket = (bucket + 1) & mask;
        }
    }

    fn upsert(&mut self, entry: T) {
        self.record::<true>(entry);
    }

    fn record<const REPLACE: bool>(&mut self, entry: T) {
        if (self.len() + 1) * 10 >= self.buckets.len() * 7 {
            self.rebuild((self.buckets.len() * 2).max(32));
        }
        let mask = self.buckets.len() - 1;
        let key = entry.key();
        let mut bucket = T::hash(key) & mask;
        while let Some(position) = self.buckets[bucket].checked_sub(1) {
            if REPLACE && self.rows[position as usize].key() == key {
                self.rows[position as usize] = entry;
                return;
            }
            bucket = (bucket + 1) & mask;
        }
        self.buckets[bucket] = u32::try_from(self.len() + 1).expect("sparse row exceeds u32");
        self.rows.push(entry);
    }
}

impl SparseKeyIndex<(SourceSpan, SymbolId)> {
    /// Multiple parameters may share a span. Preserve their binding order.
    pub fn push(&mut self, entry: (SourceSpan, SymbolId)) {
        self.record::<false>(entry);
    }
}

#[inline]
fn hash_source_span(span: SourceSpan) -> usize {
    let mut mixed = mix_u64(span.source_id.0 as u64);
    mixed ^= mix_u64((span.span.start as u64).rotate_left(17));
    mixed ^= mix_u64((span.span.end as u64).rotate_left(33));
    mixed as usize
}

/// A named static argument without a type reference. An implementation also
/// records the trait selected at its own declaration, in its own file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum StaticDescriptor {
    Declaration(SymbolId),
    Data(SymbolId),
    Machine(SymbolId),
    Conformance {
        symbol: SymbolId,
        implemented_trait: Option<SymbolId>,
    },
}

/// Resolved instruction effects. Atomic stores bind two independent type parameters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum AssemblyEffect {
    PortWritten,
    ModelSpecificWritten,
    AtomicReleaseWritten { cell: SymbolId, value: SymbolId },
}

/// Operations supplied by authenticated core declarations. The bit width
/// belongs to the declaration, even for an unsuffixed literal operand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CoreObservation {
    Collection(language_core::sealed_intrinsics::CollectionPrimitive),
    Bytes(semantic_vocabulary::ByteSequencePredicate),
    LoadLittleEndian(u16),
    StoreLittleEndian(u16),
    StoreStreamU8x16,
    StoreStreamF32x8,
    PrefetchReadT0,
    PrefetchReadNta,
    CpuPause,
    TrailingZeros(u16),
    LeadingZeros(u16),
    SwapBytes(u16),
    CountOnes(u16),
}

/// Sealed compiler-owned boundary execution identity classified at declaration admission.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum SealedBoundaryIntrinsic {
    ActivationPrepare,
    ActivationStepFixed,
    ActivationStepFixedProgress,
    ActivationStepSplit,
    ActivationStepSplitProgress,
    ActivationPark,
    ActivationResume,
    ActivationParkShared,
    ActivationParkMutable,
    ActivationOpenLease,
    ActivationLeaseGet,
    ActivationLeaseGetMutable,
    ActivationResumeLease,
    LayoutTargetFacts,
    StaticInterruptInstall,
    StaticInterruptContext,
    StaticInterruptBeginCompletion,
    StaticInterruptFinishCompletion,
    StaticInterruptArrivalFrame,
    AccessView,
    AlphaConsoleReadByte,
    AlphaConsoleWriteByte,
    NumericPrimitive,
    ActivationTryClaim,
    ActivationClaimBytes,
    ActivationClaimRelease,
    NativeBorrowSharedAt,
    NativeBorrowMutableAt,
    NativeBorrowSharedSliceAt,
    NativeBorrowMutableSliceAt,
    NativeBorrowUpgrade,
    CoreResidentInitialize,
    CoreResidentInitializePinned,
    CoreResidentMoveOut,
    CoreResidentDestroyTake,
    CoreResidentBorrowShared,
    CoreResidentBorrowMut,
    CoreResidentBorrowPinnedMut,
    CoreResidentPinnedAsRef,
    CoreResidentPinnedFieldMut,
    CoreResidentStackBackingOpen,
    CoreResidentStackBackingClose,
    CoreResidentBorrowSlice,
    CoreResidentBorrowSliceMut,
    CoreResidentAdoptZeroed,
    CoreResidentZeroInitialize,
    CoreResidentRetirePlain,
    CoreResidentRelocate,
    CoreEach(language_core::sealed_intrinsics::CoreEachOperation),
}

/// Natural-order proof-law machine role resolved by Stage 02 so Stage 05 never
/// scans raw AST items or matches `::` name suffixes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
#[repr(u8)]
pub enum NaturalOrderLemmaKind {
    SuccOfSubBetween = 0,
    NotSuccLeSelf = 1,
    NotSuccLeZero = 2,
    LeOfSuccLeSucc = 3,
    NotLtOfLeZero = 4,
    LeOfLtOfSubBetween = 5,
    SubSelf = 6,
}

impl NaturalOrderLemmaKind {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "succ_of_sub_between" => Some(Self::SuccOfSubBetween),
            "not_succ_le_self" => Some(Self::NotSuccLeSelf),
            "not_succ_le_zero" => Some(Self::NotSuccLeZero),
            "le_of_succ_le_succ" => Some(Self::LeOfSuccLeSucc),
            "not_lt_of_le_zero" => Some(Self::NotLtOfLeZero),
            "le_of_lt_of_sub_between" => Some(Self::LeOfLtOfSubBetween),
            "sub_self" => Some(Self::SubSelf),
            _ => None,
        }
    }
}

/// Classification at declaration admission. References to a user declaration
/// with the same spelling never inherit compiler-defined typing rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum IntrinsicDeclaration {
    BuildFacet(language_core::build_operations::BuildFacet),
    BuildFacetMethod(language_core::build_operations::BuildFacetMethod),
    CompositionMode,
    TypeWitness,
    UniverseLevel,
    Strict,
    Binary32,
    Binary64,
    Old,
    IntegerBounds,
    IntegerCarrier,
    FixedWidthInteger,
    IntegerQuotient,
    IntegerRemainder,
    Wrapping,
    Saturating,
    Trapping,
    MathematicalInteger,
    Natural,
    NaturalZero,
    NaturalSuccessor,
    FloatMeaning,
    FloatClass,
    FloatProjection32,
    FloatProjection64,
    FloatSemantics,
    FloatComparison,
    Proposition,
    Identity,
    Atomic,
    Boolean,
    Unsigned,
    Signed,
    Accessor,
    LayoutStorage,
    CodeLayout,
    CodeLayoutRecord,
    Predicate,
    Snapshot,
    Remainder,
    Embed,
    AddressBound,
    Extent,
    Address,
    Reflection,
    InspectRecordFields,
    VisitRuntimeFields,
    VisitRuntimeFieldsMut,
    VisitActiveFields,
    VisitActiveFieldsMut,
    FieldInfo,
    CaseInfo,
    AtomicFence,
    AtomicOutcome(language_core::atomic::AtomicCompareExchangeOutcomeIdentity),
    Quantity,
    IntervalSet,
    MachineControl,
    Resident,
    EachQuantity,
    Each,
    EachAt,
    SparseEach,
    SparseEachAt,
    ActivationClaim,
    BorrowingOpaqueActivation,
    IsMere,
    MereEquivalence,
    QuotientLift,
    UnsafeAtom(language_core::core_vocabulary::UnsafeAtom),
    BuildPlan,
    AssemblyMachineControl,
    AssemblyPortIo,
    AssemblyInterruptControl,
    CryptoRound(CryptoRound),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CryptoRound {
    AesEncrypt,
    AesEncryptLast,
    AesDecrypt,
    AesDecryptLast,
    Sha256Rounds2,
    Sha256Message1,
    Sha256Message2,
}

impl IntrinsicDeclaration {
    /// Called only for declarations in the selected core layout module.
    pub fn layout_data(name: &str) -> Option<Self> {
        use language_core::atomic::AtomicCompareExchangeOutcomeIdentity as Outcome;
        match name {
            "Accessor" => Some(Self::Accessor),
            _ => Outcome::ALL
                .into_iter()
                .find(|kind| kind.name() == name)
                .map(Self::AtomicOutcome),
        }
    }
}

/// Additive Stage 02 symbol side-table over a frozen [`SyntaxTrees`].
///
/// Dense per-node symbol bindings (`expr_syms`, `type_syms`, `item_syms`, `local_syms`)
/// use [`DenseSentinelTable`] (`0 = NONE`) sized directly from [`SyntaxTableCounts`].
/// Sparse resolution records (`call_routes`, `file_aliases`, `machine_overloads`) are
/// stored in flat vectors indexed by open-addressed `u32` bucket tables for O(1) lookup
/// and insertion with zero `HashMap`/`BTreeMap` overhead.
#[derive(Debug, Clone, Default, record_storage::Record)]
pub struct ResolvedSideTable {
    // --- Dense per-node bindings (1-based `SymbolId`, `0 = NONE`) ---
    pub expr_syms: DenseSentinelTable,
    pub type_syms: DenseSentinelTable,
    pub item_syms: DenseSentinelTable,
    pub local_syms: DenseSentinelTable,
    /// Dense reverse index from `SymbolId` (`symbol.raw() - 1`) to its unique root item
    /// index (`position + 1` in `SyntaxTrees::root_item_handles()`), `0` when absent, or
    /// `u32::MAX` when multiple non-`use` root items share one symbol.
    pub symbol_root_items: DenseSentinelTable,

    // --- Sparse resolution tables and admission metadata (serialized) ---
    /// Case declarations in increasing symbol order, paired with their data declaration.
    variant_owners: Vec<(SymbolId, SymbolId, u32)>, // Sorted by variant `SymbolId` for binary search.
    pub call_routes: CallRoutes,
    constraint_domains: SparseKeyIndex<ConstraintDomain>,
    static_descriptors: SparseKeyIndex<(SourceSpan, StaticDescriptor)>,
    /// Embedded machines have no item handle. Preserve their declaration symbols
    /// by the enclosing conformance and the ordinal in its frozen member list.
    conformance_members: SparseKeyIndex<(u64, SymbolId)>, // Key packs `(owner.raw() << 32) | ordinal`.
    pub file_aliases: SparseKeyIndex<FileAliasEntry>,
    pub sibling_imports: Vec<(SourceId, SourceId)>,
    pub product_aliases: Vec<(SourceId, Box<str>, SourceId)>,
    pub machine_overloads: SparseKeyIndex<MachineOverloadEntry>,
    pub build_sources: Vec<SourceId>,
    /// Selected Build-scoped files authenticated against the installed source bytes.
    pub build_companions: Vec<(SourceId, language_core::bundled_files::BuildCompanionFile)>,
    /// Mathematical declarations live outside the ordinary item table.
    pub mathematical_definitions: Vec<(SymbolId, syntax_trees::item::MathematicalDefinitionHandle)>,
    /// Quotient declaration and resolved carrier.
    pub quotient_carriers: Vec<(SymbolId, SymbolId)>,
    /// Closed equivalence selections after checking both relation and trait identities.
    pub quotient_equivalences: Vec<(SymbolId, SymbolId)>,
    pub quotient_relations: Vec<(SymbolId, SymbolId)>,
    pub satisfying_machines: Vec<SymbolId>,
    /// Free binary declarations available for structural laws.
    pub binary_machines: Vec<SymbolId>,
    pub domain_names: Vec<(SymbolId, Box<str>)>, // Sorted by `SymbolId` for binary search.
    /// Built-in type symbols in allocation order, excluding lexical shadows.
    pub builtin_types: Vec<SymbolId>,
    pub cast_domains: Vec<(SourceSpan, SymbolId)>,
    pub field_owners: Vec<(SymbolId, SymbolId)>,
    pub data_declarations: Vec<(SourceSpan, SymbolId)>,
    pub domain_carriers: Vec<(SourceSpan, SymbolId)>,
    pub intrinsics: Vec<(SymbolId, IntrinsicDeclaration)>, // Sorted by `SymbolId` for binary search.
    pub attached_owners: Vec<(SymbolId, SymbolId)>, // Sorted by machine `SymbolId` for binary search.
    pub proof_memberships: Vec<(SourceSpan, SymbolId)>,
    pub core_exit_sources: Vec<SourceId>,
    pub core_exit_primitive_sources: Vec<SourceId>,
    /// Selected, authenticated Core float declarations, including integer destinations.
    pub core_float_operation_sources: Vec<SourceId>,
    pub core_float_meaning_sources: Vec<SourceId>,
    pub prelude_sources: Vec<SourceId>,
    pub external_binding_sources: Vec<SourceId>,
    /// Authenticated core LayoutStorage declarations, including imported aliases' targets.
    pub layout_storage_symbols: Vec<SymbolId>,
    /// Calling parent declaration and the resolved formal policy contract.
    /// A malformed declaration must never select the default convention.
    pub calling_contracts: Vec<(SymbolId, Option<SymbolId>)>,
    /// Stage 02 alone allocates method symbols. Keep them for exact call and
    /// Build joins, including two identical headers from different packages.
    pub boundary_members: Vec<(StateSignatureHandle, SymbolId)>,
    /// Authenticated nominal entry identities for selected system methods.
    pub system_entries: Vec<(StateSignatureHandle, Box<str>)>,
    /// The owner and signature ordinal identify a nominal method, even
    /// when another trait has an identical signature.
    pub trait_members: Vec<(SymbolId, SymbolId, u32)>,
    /// A projected slot and the concrete machine it selects have distinct identities.
    pub selected_machines: Vec<(SymbolId, SymbolId)>,
    pub conformance_traits: Vec<(SymbolId, SymbolId)>,
    pub satisfied_traits: Vec<(SourceSpan, SymbolId)>,
    pub state_symbols: Vec<(syntax_trees::item::StateHandle, SymbolId)>,
    pub parameter_symbols: SparseKeyIndex<(SourceSpan, SymbolId)>,
    pub parameter_bounds: Vec<(SymbolId, SymbolId)>,
    pub nominal_contracts: Vec<(SymbolId, SymbolId)>,
    /// Boundary members in the installed Build prelude, in declaration order.
    pub build_prelude_members: Vec<(StateSignatureHandle, SymbolId)>,
    /// Public instruction effects seeded only for authenticated assembly model modules.
    pub assembly_effects: Vec<(SymbolId, AssemblyEffect)>,
    /// At most one row per selected core observation, in declaration order.
    pub core_observations: Vec<(SymbolId, CoreObservation)>,
    /// At most one row per selected sealed boundary intrinsic, in declaration order.
    pub sealed_boundary_intrinsics: Vec<(SymbolId, SealedBoundaryIntrinsic)>,
    /// Canonical bundled-core file aliases resolved by Stage 02:
    /// `(importer_source, alias_spelling, bundled_file)`.
    pub bundled_file_aliases: Vec<(
        SourceId,
        Box<str>,
        language_core::bundled_files::BundledFile,
    )>,
    /// Candidate natural-order proof-law machine symbols resolved by Stage 02.
    pub natural_order_lemmas: Vec<(NaturalOrderLemmaKind, SymbolId)>,
    /// Verified upstream Section 6 `.psi` interfaces loaded without parsing upstream bodies.
    pub imported_interfaces: Vec<ImportedInterfaceSummary>,
    /// Sorted by `symbol` for O(log K) lookup of imported public declarations.
    pub imported_symbol_bindings: Vec<ImportedSymbolBinding>,
    /// Sorted by `symbol` for O(log K) lookup of imported 64-byte machine summaries.
    pub imported_machine_summaries: Vec<ResolvedImportedMachine>,
    pub resolve_refusals: Vec<ResolveRefusal>,

    /// Machine symbols whose bodies were deferred (e.g. disabled registered test groups) and never referenced.
    #[record(skip)]
    pub deferred_body_symbols: Vec<SymbolId>,
    pub registered_test_machines: Vec<SymbolId>,
    /// All resolved file import aliases `(importer_source, alias_spelling, target_source)` for diagnostic disambiguation.
    #[record(skip)]
    pub file_alias_spellings: Vec<(SourceId, Box<str>, SourceId)>,
}

impl PartialEq for ResolvedSideTable {
    fn eq(&self, other: &Self) -> bool {
        self.expr_syms == other.expr_syms
            && self.type_syms == other.type_syms
            && self.item_syms == other.item_syms
            && self.local_syms == other.local_syms
            && self.symbol_root_items == other.symbol_root_items
            && self.call_routes == other.call_routes
            && self.constraint_domains == other.constraint_domains
            && self.static_descriptors == other.static_descriptors
            && self.conformance_members == other.conformance_members
            && self.file_aliases == other.file_aliases
            && self.product_aliases == other.product_aliases
            && self.machine_overloads == other.machine_overloads
            && self.build_sources == other.build_sources
            && self.build_companions == other.build_companions
            && self.mathematical_definitions == other.mathematical_definitions
            && self.sibling_imports == other.sibling_imports
            && self.builtin_types == other.builtin_types
            && self.quotient_carriers == other.quotient_carriers
            && self.quotient_equivalences == other.quotient_equivalences
            && self.quotient_relations == other.quotient_relations
            && self.satisfying_machines == other.satisfying_machines
            && self.binary_machines == other.binary_machines
            && self.intrinsics == other.intrinsics
            && self.attached_owners == other.attached_owners
            && self.domain_names == other.domain_names
            && self.cast_domains == other.cast_domains
            && self.field_owners == other.field_owners
            && self.data_declarations == other.data_declarations
            && self.domain_carriers == other.domain_carriers
            && self.proof_memberships == other.proof_memberships
            && self.variant_owners == other.variant_owners
            && self.core_exit_sources == other.core_exit_sources
            && self.core_exit_primitive_sources == other.core_exit_primitive_sources
            && self.core_float_operation_sources == other.core_float_operation_sources
            && self.core_float_meaning_sources == other.core_float_meaning_sources
            && self.prelude_sources == other.prelude_sources
            && self.external_binding_sources == other.external_binding_sources
            && self.layout_storage_symbols == other.layout_storage_symbols
            && self.calling_contracts == other.calling_contracts
            && self.boundary_members == other.boundary_members
            && self.system_entries == other.system_entries
            && self.trait_members == other.trait_members
            && self.selected_machines == other.selected_machines
            && self.conformance_traits == other.conformance_traits
            && self.satisfied_traits == other.satisfied_traits
            && self.registered_test_machines == other.registered_test_machines
            && self.state_symbols == other.state_symbols
            && self.parameter_symbols == other.parameter_symbols
            && self.parameter_bounds == other.parameter_bounds
            && self.nominal_contracts == other.nominal_contracts
            && self.build_prelude_members == other.build_prelude_members
            && self.assembly_effects == other.assembly_effects
            && self.core_observations == other.core_observations
            && self.sealed_boundary_intrinsics == other.sealed_boundary_intrinsics
            && self.bundled_file_aliases == other.bundled_file_aliases
            && self.natural_order_lemmas == other.natural_order_lemmas
            && self.imported_interfaces == other.imported_interfaces
            && self.imported_symbol_bindings == other.imported_symbol_bindings
            && self.imported_machine_summaries == other.imported_machine_summaries
            && self.resolve_refusals == other.resolve_refusals
    }
}

impl Eq for ResolvedSideTable {}

/// Dense expression, type, and local symbol writes produced by a parallel body
/// resolution chunk and merged back into a [`ResolvedSideTable`].
#[derive(Clone, Copy, Debug)]
pub struct BodyChunkWrites<'a> {
    pub expr_writes: &'a [(u32, u32)],
    pub type_writes: &'a [(u32, u32)],
    pub local_writes: &'a [(u32, u32)],
    pub item_writes: &'a [(u32, u32)],
}

impl ResolvedSideTable {
    /// Releases expression/local body-resolution tables once Stage 05 has
    /// extracted all machine bodies, keeping item, type, trait, boundary, and
    /// conformance tables intact for post-lowering assembly.
    pub fn release_body_tables(&mut self) {
        self.expr_syms = DenseSentinelTable::default();
        self.local_syms = DenseSentinelTable::default();
        self.call_routes = CallRoutes::default();
        self.machine_overloads = SparseKeyIndex::default();
        self.cast_domains = Vec::new();
        self.proof_memberships = Vec::new();
    }

    /// Pre-sizes all dense sentinel tables in O(1) from frozen syntax arena counts.
    pub fn from_counts(counts: SyntaxTableCounts) -> Self {
        Self {
            expr_syms: DenseSentinelTable::new(counts.expression_count),
            type_syms: DenseSentinelTable::new(counts.type_reference_count),
            item_syms: DenseSentinelTable::new(counts.item_count),
            local_syms: DenseSentinelTable::new(counts.statement_count),
            symbol_root_items: DenseSentinelTable::default(),
            call_routes: CallRoutes::default(),
            constraint_domains: SparseKeyIndex::default(),
            static_descriptors: SparseKeyIndex::default(),
            conformance_members: SparseKeyIndex::default(),
            file_aliases: SparseKeyIndex::default(),
            sibling_imports: Vec::new(),
            product_aliases: Vec::new(),
            machine_overloads: SparseKeyIndex::default(),
            build_sources: Vec::new(),
            build_companions: Vec::new(),
            mathematical_definitions: Vec::new(),
            quotient_carriers: Vec::new(),
            quotient_equivalences: Vec::new(),
            quotient_relations: Vec::new(),
            satisfying_machines: Vec::new(),
            binary_machines: Vec::new(),
            domain_names: Vec::new(),
            builtin_types: Vec::new(),
            cast_domains: Vec::new(),
            field_owners: Vec::new(),
            data_declarations: Vec::new(),
            domain_carriers: Vec::new(),
            intrinsics: Vec::new(),
            attached_owners: Vec::new(),
            proof_memberships: Vec::new(),
            variant_owners: Vec::new(),
            core_exit_sources: Vec::new(),
            core_exit_primitive_sources: Vec::new(),
            core_float_operation_sources: Vec::new(),
            core_float_meaning_sources: Vec::new(),
            prelude_sources: Vec::new(),
            external_binding_sources: Vec::new(),
            layout_storage_symbols: Vec::new(),
            calling_contracts: Vec::new(),
            boundary_members: Vec::new(),
            system_entries: Vec::new(),
            trait_members: Vec::new(),
            selected_machines: Vec::new(),
            conformance_traits: Vec::new(),
            satisfied_traits: Vec::new(),
            state_symbols: Vec::new(),
            parameter_symbols: SparseKeyIndex::default(),
            parameter_bounds: Vec::new(),
            nominal_contracts: Vec::new(),
            build_prelude_members: Vec::new(),
            assembly_effects: Vec::new(),
            core_observations: Vec::new(),
            sealed_boundary_intrinsics: Vec::new(),
            bundled_file_aliases: Vec::new(),
            natural_order_lemmas: Vec::new(),
            imported_interfaces: Vec::new(),
            imported_symbol_bindings: Vec::new(),
            imported_machine_summaries: Vec::new(),
            resolve_refusals: Vec::new(),
            deferred_body_symbols: Vec::new(),
            registered_test_machines: Vec::new(),
            file_alias_spellings: Vec::new(),
        }
    }

    /// Register each case as the resolver allocates its symbol.
    pub fn record_variant_owner(&mut self, variant: SymbolId, owner: SymbolId, ordinal: u32) {
        debug_assert!(self.variant_owners.last().is_none_or(|row| row.0 < variant));
        self.variant_owners.push((variant, owner, ordinal));
    }

    pub fn core_observation(&self, symbol: SymbolId) -> Option<CoreObservation> {
        self.core_observations
            .iter()
            .find_map(|&(declaration, operation)| (declaration == symbol).then_some(operation))
    }

    pub fn sealed_boundary_intrinsic(&self, symbol: SymbolId) -> Option<SealedBoundaryIntrinsic> {
        self.sealed_boundary_intrinsics
            .iter()
            .find_map(|&(declaration, intrinsic)| (declaration == symbol).then_some(intrinsic))
    }

    pub fn bundled_file_for_alias(
        &self,
        importer_source: SourceId,
        alias: &str,
    ) -> Option<language_core::bundled_files::BundledFile> {
        self.bundled_file_aliases
            .iter()
            .find_map(|(importer, name, file)| {
                (*importer == importer_source && name.as_ref() == alias).then_some(*file)
            })
    }

    pub fn natural_order_lemmas_for(
        &self,
        kind: NaturalOrderLemmaKind,
    ) -> impl Iterator<Item = SymbolId> + '_ {
        self.natural_order_lemmas
            .iter()
            .filter_map(move |&(entry_kind, symbol)| (entry_kind == kind).then_some(symbol))
    }

    #[inline]
    pub fn imported_interface_count(&self) -> usize {
        self.imported_interfaces.len()
    }

    /// O(log K) lookup of an imported Section 6 public declaration binding by Stage 02 [`SymbolId`].
    #[inline]
    pub fn lookup_imported_symbol(&self, symbol: SymbolId) -> Option<&ImportedSymbolBinding> {
        let index = self
            .imported_symbol_bindings
            .binary_search_by_key(&symbol, |binding| binding.symbol)
            .ok()?;
        Some(&self.imported_symbol_bindings[index])
    }

    /// O(log K) lookup of an imported 64-byte [`ImportedMachineSummary`] by Stage 02 [`SymbolId`].
    #[inline]
    pub fn lookup_imported_machine_summary(
        &self,
        symbol: SymbolId,
    ) -> Option<&ResolvedImportedMachine> {
        let index = self
            .imported_machine_summaries
            .binary_search_by_key(&symbol, |entry| entry.symbol)
            .ok()?;
        Some(&self.imported_machine_summaries[index])
    }

    /// Pre-sizes all dense sentinel tables directly from a frozen [`DenseSyntaxIndex`].
    pub fn from_dense_index(dense_index: &DenseSyntaxIndex) -> Self {
        Self::from_counts(dense_index.table_counts())
    }

    /// Returns `true` when no resolution refusals have been recorded.
    #[inline]
    /// Creates a lightweight fork carrying only Pass-1 read-only metadata so
    /// parallel Pass-2 body chunks can resolve independently without cloning
    /// dense expression/type/local tables.
    pub fn fork_for_body_chunk(&self) -> Self {
        Self::default()
    }

    /// Merges one parallel Pass-2 body chunk back into `self` in deterministic
    /// chunk order, shifting any chunk-local transient `SymbolId` (`>= transient_base`)
    /// by `transient_delta`.
    pub fn merge_body_chunk(
        &mut self,
        chunk: Self,
        base_parameter_symbols_len: usize,
        writes: BodyChunkWrites<'_>,
        transient_base: usize,
        transient_delta: usize,
    ) {
        let BodyChunkWrites {
            expr_writes,
            type_writes,
            local_writes,
            item_writes,
        } = writes;
        let remap_id = |id: SymbolId| -> SymbolId {
            let slot = id.zero_based_index();
            if slot >= transient_base {
                SymbolId::from_zero_based(slot + transient_delta)
            } else {
                id
            }
        };
        let remap_raw = |raw: u32| -> u32 {
            if raw == 0 {
                0
            } else {
                let slot = (raw - 1) as usize;
                if slot >= transient_base {
                    (slot + transient_delta + 1) as u32
                } else {
                    raw
                }
            }
        };

        for &(slot, raw) in expr_writes {
            self.expr_syms.set_raw_slot(slot as usize, remap_raw(raw));
        }
        for &(slot, raw) in type_writes {
            self.type_syms.set_raw_slot(slot as usize, remap_raw(raw));
        }
        for &(slot, raw) in local_writes {
            self.local_syms.set_raw_slot(slot as usize, remap_raw(raw));
        }
        for &(slot, raw) in item_writes {
            self.item_syms.set_raw_slot(slot as usize, remap_raw(raw));
        }

        for mut entry in chunk.call_routes {
            entry.route.kind = match entry.route.kind {
                CallRouteKind::Ordinary => CallRouteKind::Ordinary,
                CallRouteKind::PublicOnly => CallRouteKind::PublicOnly,
                CallRouteKind::RootPath => CallRouteKind::RootPath,
                CallRouteKind::RootDescription => CallRouteKind::RootDescription,
                CallRouteKind::Product => CallRouteKind::Product,
                CallRouteKind::InstalledBuild(operation) => {
                    CallRouteKind::InstalledBuild(operation)
                }
                CallRouteKind::DesignatedBuild(call) => CallRouteKind::DesignatedBuild(call),
                CallRouteKind::CpuSupports(feature) => CallRouteKind::CpuSupports(feature),
                CallRouteKind::DataLayout(query) => CallRouteKind::DataLayout(query),
                CallRouteKind::Requires => CallRouteKind::Requires,
                CallRouteKind::Ensures => CallRouteKind::Ensures,
                CallRouteKind::Holds => CallRouteKind::Holds,
                CallRouteKind::ParameterMember(symbol) => {
                    CallRouteKind::ParameterMember(remap_id(symbol))
                }
            };
            self.call_routes.record(entry);
        }

        for mut entry in chunk.constraint_domains.rows {
            entry.symbol = remap_id(entry.symbol);
            self.constraint_domains.upsert(entry);
        }

        for (span, descriptor) in chunk.static_descriptors.rows {
            let remapped = match descriptor {
                StaticDescriptor::Declaration(symbol) => {
                    StaticDescriptor::Declaration(remap_id(symbol))
                }
                StaticDescriptor::Data(symbol) => StaticDescriptor::Data(remap_id(symbol)),
                StaticDescriptor::Machine(symbol) => StaticDescriptor::Machine(remap_id(symbol)),
                StaticDescriptor::Conformance {
                    symbol,
                    implemented_trait,
                } => StaticDescriptor::Conformance {
                    symbol: remap_id(symbol),
                    implemented_trait: implemented_trait.map(remap_id),
                },
            };
            if !self.bind_static_descriptor(span, remapped) {
                let symbol = match remapped {
                    StaticDescriptor::Declaration(symbol)
                    | StaticDescriptor::Data(symbol)
                    | StaticDescriptor::Machine(symbol)
                    | StaticDescriptor::Conformance { symbol, .. } => symbol,
                };
                self.record_refusal(ResolveRefusal {
                    kind: ResolveRefusalKind::InvalidHandle,
                    span,
                    existing_symbol: Some(symbol),
                    related_symbol: None,
                    type_lookup: None,
                });
            }
        }

        self.quotient_carriers.extend(
            chunk
                .quotient_carriers
                .into_iter()
                .map(|(owner, carrier)| (remap_id(owner), remap_id(carrier))),
        );
        self.quotient_equivalences.extend(
            chunk
                .quotient_equivalences
                .into_iter()
                .map(|(owner, eq)| (remap_id(owner), remap_id(eq))),
        );
        self.quotient_relations.extend(
            chunk
                .quotient_relations
                .into_iter()
                .map(|(owner, rel)| (remap_id(owner), remap_id(rel))),
        );
        self.satisfying_machines
            .extend(chunk.satisfying_machines.into_iter().map(remap_id));
        self.cast_domains.extend(
            chunk
                .cast_domains
                .into_iter()
                .map(|(span, domain)| (span, remap_id(domain))),
        );
        self.domain_carriers.extend(
            chunk
                .domain_carriers
                .into_iter()
                .map(|(span, carrier)| (span, remap_id(carrier))),
        );
        self.proof_memberships.extend(
            chunk
                .proof_memberships
                .into_iter()
                .map(|(span, symbol)| (span, remap_id(symbol))),
        );
        self.calling_contracts.extend(
            chunk
                .calling_contracts
                .into_iter()
                .map(|(calling, contract)| (remap_id(calling), contract.map(remap_id))),
        );
        self.selected_machines.extend(
            chunk
                .selected_machines
                .into_iter()
                .map(|(member, symbol)| (remap_id(member), remap_id(symbol))),
        );
        self.satisfied_traits.extend(
            chunk
                .satisfied_traits
                .into_iter()
                .map(|(span, symbol)| (span, remap_id(symbol))),
        );
        self.state_symbols.extend(
            chunk
                .state_symbols
                .into_iter()
                .map(|(state, symbol)| (state, remap_id(symbol))),
        );
        if chunk.parameter_symbols.len() > base_parameter_symbols_len {
            for (span, symbol) in chunk
                .parameter_symbols
                .rows
                .into_iter()
                .skip(base_parameter_symbols_len)
            {
                self.bind_parameter_symbol(span, remap_id(symbol));
            }
        }
        self.parameter_bounds.extend(
            chunk
                .parameter_bounds
                .into_iter()
                .map(|(parameter, required)| (remap_id(parameter), remap_id(required))),
        );
        self.nominal_contracts.extend(
            chunk
                .nominal_contracts
                .into_iter()
                .map(|(parameter, symbol)| (remap_id(parameter), remap_id(symbol))),
        );
        self.deferred_body_symbols
            .extend(chunk.deferred_body_symbols.into_iter().map(remap_id));
        for mut refusal in chunk.resolve_refusals {
            refusal.existing_symbol = refusal.existing_symbol.map(remap_id);
            refusal.related_symbol = refusal.related_symbol.map(remap_id);
            self.record_refusal(refusal);
        }
    }

    pub fn is_ok(&self) -> bool {
        self.resolve_refusals.is_empty()
    }

    /// Resolve a Build operator family against its already selected trait.
    /// Overloads retain separate symbols even when they share a spelling.
    pub fn operator_family(
        &self,
        syntax: &SyntaxTrees,
        owner: SymbolId,
        path: &str,
    ) -> Option<Vec<SymbolId>> {
        let (_, name) = semantic_vocabulary::SourceLocator::parse(path)?.direct_member()?;
        Some(
            self.boundary_members
                .iter()
                .filter_map(|&(handle, member)| {
                    let signature = syntax.items.state_signature(handle);
                    (signature.spelling.is_some()
                        && signature.name.as_str(syntax) == name
                        && self.trait_method(member)?.0 == owner)
                        .then_some(member)
                })
                .collect(),
        )
    }

    pub fn boundary_member(&self, signature: StateSignatureHandle) -> Option<SymbolId> {
        self.boundary_members
            .iter()
            .find_map(|&(handle, symbol)| (handle == signature).then_some(symbol))
    }

    /// The trait selected for this exact satisfies clause, including its package.
    pub fn satisfied_trait(&self, name: SourceSpan) -> Option<SymbolId> {
        self.satisfied_traits
            .iter()
            .find_map(|&(span, symbol)| (span == name).then_some(symbol))
    }

    pub fn conformance_trait(&self, conformance: SymbolId) -> Option<SymbolId> {
        self.conformance_traits
            .iter()
            .find_map(|&(owner, symbol)| (owner == conformance).then_some(symbol))
    }

    /// Binds `expression` to `symbol` in `expr_syms`. Returns `false` if `expression`
    /// is not indexed in `dense_index`.
    #[inline]
    pub fn bind_expression_symbol(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        expression: ExpressionHandle,
        symbol: SymbolId,
    ) -> bool {
        self.expr_syms
            .set_raw(&dense_index.expressions, expression, symbol.raw())
    }

    /// Looks up the resolved symbol bound to `expression`, or `None` if unbound/unindexed.
    #[inline]
    pub fn expression_symbol(
        &self,
        dense_index: &DenseSyntaxIndex,
        expression: ExpressionHandle,
    ) -> Option<SymbolId> {
        self.expr_syms
            .get_raw(&dense_index.expressions, expression)
            .and_then(SymbolId::new)
    }

    /// Binds `type_reference` to `symbol` in `type_syms`.
    #[inline]
    pub fn bind_type_symbol(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        type_reference: TypeReferenceHandle,
        symbol: SymbolId,
    ) -> bool {
        self.type_syms
            .set_raw(&dense_index.type_references, type_reference, symbol.raw())
    }

    /// Looks up the resolved symbol bound to `type_reference`, or `None` if unbound/unindexed.
    #[inline]
    pub fn type_symbol(
        &self,
        dense_index: &DenseSyntaxIndex,
        type_reference: TypeReferenceHandle,
    ) -> Option<SymbolId> {
        self.type_syms
            .get_raw(&dense_index.type_references, type_reference)
            .and_then(SymbolId::new)
    }

    /// Retain the result of qualified lookup at this exact path occurrence.
    /// A copied occurrence must keep its original binding.
    pub fn bind_static_descriptor(
        &mut self,
        span: SourceSpan,
        descriptor: StaticDescriptor,
    ) -> bool {
        if span.span.is_empty() {
            return false;
        }
        if let Some(existing) = self.static_descriptor(span) {
            return existing == descriptor;
        }
        self.static_descriptors.upsert((span, descriptor));
        true
    }

    fn static_descriptor(&self, span: SourceSpan) -> Option<StaticDescriptor> {
        let position = self.static_descriptors.find(span)?;
        Some(self.static_descriptors[position].1)
    }

    /// Clears recorded static descriptors (used by fail-closed negative-twin tests).
    #[inline]
    pub fn clear_static_descriptors(&mut self) {
        self.static_descriptors = SparseKeyIndex::default();
    }

    pub fn imports_sibling(&self, importer: SourceId, selected: SourceId) -> bool {
        self.sibling_imports.contains(&(importer, selected))
    }

    pub fn unique_intrinsic(&self, kind: IntrinsicDeclaration) -> Option<SymbolId> {
        let mut matches = self
            .intrinsics
            .iter()
            .filter_map(|&(symbol, intrinsic)| (intrinsic == kind).then_some(symbol));
        let symbol = matches.next()?;
        matches.next().is_none().then_some(symbol)
    }

    pub fn intrinsic(&self, symbol: u32) -> Option<IntrinsicDeclaration> {
        let index = self
            .intrinsics
            .binary_search_by_key(&symbol, |entry| entry.0.raw())
            .ok()?;
        Some(self.intrinsics[index].1)
    }

    pub fn is_strict_type(&self, dense: &DenseSyntaxIndex, reference: TypeReferenceHandle) -> bool {
        self.type_symbol(dense, reference)
            .and_then(|symbol| self.intrinsic(symbol.raw()))
            == Some(IntrinsicDeclaration::Strict)
    }

    pub fn attached_owner(&self, machine: SymbolId) -> Option<SymbolId> {
        let index = self
            .attached_owners
            .binary_search_by_key(&machine, |entry| entry.0)
            .ok()?;
        Some(self.attached_owners[index].1)
    }

    pub fn cast_domain(&self, name: SourceSpan) -> Option<SymbolId> {
        self.cast_domains
            .iter()
            .find_map(|&(span, symbol)| (name == span).then_some(symbol))
    }
    pub fn domain_name(&self, symbol: u32) -> Option<&str> {
        let slot = self
            .domain_names
            .binary_search_by_key(&symbol, |row| row.0.raw())
            .ok()?;
        Some(&self.domain_names[slot].1)
    }

    pub fn quotient_relation(&self, owner: u32) -> Option<SymbolId> {
        self.quotient_relations
            .iter()
            .find_map(|row| (row.0.raw() == owner).then_some(row.1))
    }
    pub fn quotient_equivalence(&self, owner: u32) -> Option<SymbolId> {
        let (_, conformance) = self
            .quotient_equivalences
            .iter()
            .find(|row| row.0.raw() == owner)?;
        let role = self.intrinsic(self.conformance_trait(*conformance)?.raw())?;
        (role == IntrinsicDeclaration::MereEquivalence).then_some(*conformance)
    }

    pub fn domain_named(&self, symbol: u32, name: &str) -> bool {
        self.domain_names
            .binary_search_by_key(&symbol, |row| row.0.raw())
            .is_ok_and(|index| self.domain_names[index].1.as_ref() == name)
    }

    pub fn variant_owner(&self, symbol: SymbolId) -> Option<(SymbolId, u32)> {
        let index = self
            .variant_owners
            .binary_search_by_key(&symbol, |row| row.0)
            .ok()?;
        let (_, owner, ordinal) = self.variant_owners[index];
        Some((owner, ordinal))
    }

    pub fn static_argument_symbol(
        &self,
        dense: &DenseSyntaxIndex,
        argument: &syntax_trees::expression::StaticMachineArgument,
    ) -> Option<SymbolId> {
        if argument.type_reference.is_valid() {
            return self.type_symbol(dense, argument.type_reference);
        }
        let span = argument.path.last()?.source_span();
        match self.static_descriptor(span)? {
            StaticDescriptor::Data(symbol)
            | StaticDescriptor::Machine(symbol)
            | StaticDescriptor::Declaration(symbol)
            | StaticDescriptor::Conformance { symbol, .. } => Some(symbol),
        }
    }

    pub fn static_data_argument(&self, span: SourceSpan) -> Option<SymbolId> {
        match self.static_descriptor(span)? {
            StaticDescriptor::Data(symbol) => Some(symbol),
            StaticDescriptor::Declaration(_)
            | StaticDescriptor::Machine(_)
            | StaticDescriptor::Conformance { .. } => None,
        }
    }

    pub fn static_machine_argument(&self, span: SourceSpan) -> Option<SymbolId> {
        match self.static_descriptor(span)? {
            StaticDescriptor::Machine(symbol) => Some(symbol),
            StaticDescriptor::Declaration(_)
            | StaticDescriptor::Data(_)
            | StaticDescriptor::Conformance { .. } => None,
        }
    }

    pub fn static_machine_uses(&self) -> impl Iterator<Item = (SourceSpan, SymbolId)> + '_ {
        self.static_descriptors
            .iter()
            .filter_map(|&(span, descriptor)| match descriptor {
                StaticDescriptor::Machine(symbol) => Some((span, symbol)),
                StaticDescriptor::Declaration(_)
                | StaticDescriptor::Data(_)
                | StaticDescriptor::Conformance { .. } => None,
            })
    }

    pub fn all_static_descriptor_uses(&self) -> impl Iterator<Item = (SourceSpan, SymbolId)> + '_ {
        self.static_descriptors
            .iter()
            .flat_map(|&(span, descriptor)| {
                let (first, second) = match descriptor {
                    StaticDescriptor::Declaration(symbol)
                    | StaticDescriptor::Data(symbol)
                    | StaticDescriptor::Machine(symbol) => (Some(symbol), None),
                    StaticDescriptor::Conformance {
                        symbol,
                        implemented_trait,
                    } => (Some(symbol), implemented_trait),
                };
                first
                    .into_iter()
                    .chain(second)
                    .map(move |symbol| (span, symbol))
            })
    }

    pub fn all_constraint_domains(&self) -> impl Iterator<Item = (u32, SymbolId)> + '_ {
        self.constraint_domains
            .iter()
            .map(|entry| (entry.type_slot, entry.symbol))
    }

    pub fn all_variant_owners(&self) -> &[(SymbolId, SymbolId, u32)] {
        &self.variant_owners
    }

    pub fn all_conformance_members(&self) -> impl Iterator<Item = (SymbolId, SymbolId)> + '_ {
        self.conformance_members
            .iter()
            .filter_map(|&(key, member)| {
                let owner = SymbolId::new((key >> 32) as u32)?;
                Some((owner, member))
            })
    }

    pub fn static_conformance_symbol(&self, span: SourceSpan) -> Option<SymbolId> {
        match self.static_descriptor(span)? {
            StaticDescriptor::Conformance { symbol, .. } => Some(symbol),
            StaticDescriptor::Declaration(_)
            | StaticDescriptor::Data(_)
            | StaticDescriptor::Machine(_) => None,
        }
    }

    pub fn static_conformance_argument(&self, span: SourceSpan) -> Option<(SymbolId, SymbolId)> {
        match self.static_descriptor(span)? {
            StaticDescriptor::Conformance {
                symbol,
                implemented_trait,
            } => Some((symbol, implemented_trait?)),
            StaticDescriptor::Declaration(_)
            | StaticDescriptor::Data(_)
            | StaticDescriptor::Machine(_) => None,
        }
    }

    /// Forwarded specializations retain the descriptor symbol without the original call span.
    pub fn has_static_conformance(&self, implementation: SymbolId, required: SymbolId) -> bool {
        let expected = StaticDescriptor::Conformance {
            symbol: implementation,
            implemented_trait: Some(required),
        };
        self.static_descriptors
            .iter()
            .any(|(_, descriptor)| *descriptor == expected)
    }

    pub fn bind_parameter_symbol(&mut self, span: SourceSpan, symbol: SymbolId) {
        self.parameter_symbols.push((span, symbol));
    }

    pub fn parameter_symbol(&self, span: SourceSpan) -> Option<SymbolId> {
        let position = self.parameter_symbols.find(span)?;
        Some(self.parameter_symbols[position].1)
    }

    pub fn find_parameter_symbol_matching(
        &self,
        span: SourceSpan,
        mut predicate: impl FnMut(SymbolId) -> bool,
    ) -> Option<SymbolId> {
        let position = self
            .parameter_symbols
            .find_matching(span, |entry| predicate(entry.1))?;
        Some(self.parameter_symbols[position].1)
    }

    pub fn trait_method(&self, member: SymbolId) -> Option<(SymbolId, u32)> {
        self.trait_members
            .iter()
            .find_map(|&(candidate, owner, ordinal)| {
                (candidate == member).then_some((owner, ordinal))
            })
    }

    pub fn conformance_member_location(&self, member: SymbolId) -> Option<(SymbolId, u32)> {
        let &(key, _) = self
            .conformance_members
            .iter()
            .find(|(_, candidate)| *candidate == member)?;
        Some((SymbolId::new((key >> 32) as u32)?, key as u32))
    }

    pub fn conformance_member_owner(&self, member: SymbolId) -> Option<SymbolId> {
        self.conformance_member_location(member)
            .map(|(owner, _)| owner)
    }

    pub fn selected_machine(&self, member: SymbolId) -> Option<SymbolId> {
        self.selected_machines
            .iter()
            .find_map(|&(candidate, target)| (candidate == member).then_some(target))
    }

    pub fn bind_conformance_member(&mut self, owner: SymbolId, ordinal: usize, member: SymbolId) {
        let ordinal = u32::try_from(ordinal).expect("member belongs to a u32 syntax span");
        let key = u64::from(owner.raw()) << 32 | u64::from(ordinal);
        self.conformance_members.upsert((key, member));
    }

    pub fn conformance_member_symbol(&self, owner: u32, ordinal: usize) -> Option<SymbolId> {
        let key = u64::from(owner) << 32 | u64::from(u32::try_from(ordinal).ok()?);
        let position = self.conformance_members.find(key)?;
        Some(self.conformance_members[position].1)
    }

    /// Record a resolved domain by its zero-based position in the frozen constraint list.
    /// Repeated visits must agree on the declaration for this occurrence.
    pub fn bind_constraint_domain(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        type_reference: TypeReferenceHandle,
        ordinal: usize,
        symbol: SymbolId,
    ) -> bool {
        let Some(type_slot) = dense_index.type_reference_slot(type_reference) else {
            return false;
        };
        let Ok(ordinal) = u32::try_from(ordinal) else {
            return false;
        };
        let entry = ConstraintDomain {
            type_slot,
            ordinal,
            symbol,
        };
        if let Some(position) = self.constraint_domains.find(entry.key()) {
            return self.constraint_domains[position].symbol == symbol;
        }
        self.constraint_domains.upsert(entry);
        true
    }

    /// Look up the exact declaration of a constraint, keeping unresolved positions empty.
    pub fn constraint_domain(
        &self,
        dense_index: &DenseSyntaxIndex,
        type_reference: TypeReferenceHandle,
        ordinal: usize,
    ) -> Option<SymbolId> {
        let type_slot = dense_index.type_reference_slot(type_reference)?;
        let ordinal = u32::try_from(ordinal).ok()?;
        let position = self.constraint_domains.find((type_slot, ordinal))?;
        Some(self.constraint_domains[position].symbol)
    }

    /// Binds `item` to `symbol` in `item_syms`.
    #[inline]
    pub fn bind_item_symbol(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        item: ItemHandle,
        symbol: SymbolId,
    ) -> bool {
        self.item_syms
            .set_raw(&dense_index.items, item, symbol.raw())
    }

    /// Looks up the resolved symbol bound to `item`, or `None` if unbound/unindexed.
    #[inline]
    pub fn item_symbol(
        &self,
        dense_index: &DenseSyntaxIndex,
        item: ItemHandle,
    ) -> Option<SymbolId> {
        self.item_syms
            .get_raw(&dense_index.items, item)
            .and_then(SymbolId::new)
    }

    /// Rebuilds the O(1) dense reverse index from `SymbolId` to unique non-`use` root items.
    pub fn rebuild_symbol_root_items(&mut self, ast: &SyntaxTrees, dense_index: &DenseSyntaxIndex) {
        self.symbol_root_items
            .as_mut_slice()
            .fill(DenseSentinelTable::NONE);
        self.append_symbol_root_items(ast, dense_index, 0);
    }

    /// Appends root items from `start_root..` into `symbol_root_items` without disturbing
    /// earlier prefix entries (used by recycled Build prelude tables).
    pub fn append_symbol_root_items(
        &mut self,
        ast: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        start_root: usize,
    ) {
        let handles = ast.root_item_handles();
        let Some(slice) = handles.get(start_root..) else {
            return;
        };
        let mut max_slot = self.symbol_root_items.len();
        for &handle in slice {
            if matches!(ast.root_item(handle), syntax_trees::item::Item::Use(_)) {
                continue;
            }
            if let Some(symbol) = self.item_symbol(dense_index, handle) {
                max_slot = max_slot.max(symbol.raw() as usize);
            }
        }
        if max_slot > self.symbol_root_items.len() {
            self.symbol_root_items.resize(max_slot);
        }
        let item_syms = &self.item_syms;
        let slots = self.symbol_root_items.as_mut_slice();
        for (offset, &handle) in slice.iter().enumerate() {
            if matches!(ast.root_item(handle), syntax_trees::item::Item::Use(_)) {
                continue;
            }
            let Some(symbol) = item_syms
                .get_raw(&dense_index.items, handle)
                .and_then(SymbolId::new)
            else {
                continue;
            };
            let slot = (symbol.raw() - 1) as usize;
            let encoded =
                u32::try_from(start_root + offset + 1).expect("root item ordinal fits in u32");
            debug_assert!(
                encoded != u32::MAX,
                "root item ordinal collides with ambiguous sentinel"
            );
            let current = slots[slot];
            if current == DenseSentinelTable::NONE {
                slots[slot] = encoded;
            } else if current != encoded {
                slots[slot] = u32::MAX;
            }
        }
    }

    /// Looks up the non-`use` root item bound to `symbol` in O(1), distinguishing absent
    /// bindings from ambiguous multi-item bindings.
    #[inline]
    pub fn lookup_root_item_for_symbol(
        &self,
        ast: &SyntaxTrees,
        symbol: SymbolId,
    ) -> RootItemLookup {
        let Some(encoded) = self
            .symbol_root_items
            .get_raw_slot((symbol.raw() - 1) as usize)
        else {
            return RootItemLookup::Absent;
        };
        if encoded == u32::MAX {
            return RootItemLookup::Ambiguous;
        }
        match ast.root_item_handles().get((encoded - 1) as usize).copied() {
            Some(handle) => RootItemLookup::Unique(handle),
            None => RootItemLookup::Absent,
        }
    }

    /// Returns the unique non-`use` root item bound to `symbol` in O(1), failing closed
    /// (`None`) when absent or when multiple root items share `symbol`.
    #[inline]
    pub fn unique_item_for_symbol(
        &self,
        ast: &SyntaxTrees,
        symbol: SymbolId,
    ) -> Option<ItemHandle> {
        match self.lookup_root_item_for_symbol(ast, symbol) {
            RootItemLookup::Unique(handle) => Some(handle),
            RootItemLookup::Absent | RootItemLookup::Ambiguous => None,
        }
    }

    /// Returns `true` when at least one non-`use` root item binds `symbol`, in O(1).
    #[inline]
    pub fn has_root_item_for_symbol(&self, symbol: SymbolId) -> bool {
        self.symbol_root_items
            .get_raw_slot((symbol.raw() - 1) as usize)
            .is_some()
    }

    /// Binds a local-declaration `statement` to `symbol` in `local_syms`.
    #[inline]
    pub fn bind_local_symbol(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        statement: StatementHandle,
        symbol: SymbolId,
    ) -> bool {
        self.local_syms
            .set_raw(&dense_index.statements, statement, symbol.raw())
    }

    /// Looks up the local symbol declared by `statement`, or `None` if unbound/unindexed.
    #[inline]
    pub fn local_symbol(
        &self,
        dense_index: &DenseSyntaxIndex,
        statement: StatementHandle,
    ) -> Option<SymbolId> {
        self.local_syms
            .get_raw(&dense_index.statements, statement)
            .and_then(SymbolId::new)
    }

    /// Records or updates the sparse [`CallRoute`] for `expression` in O(1) amortized time.
    pub fn record_call_route(
        &mut self,
        dense_index: &DenseSyntaxIndex,
        expression: ExpressionHandle,
        route: CallRoute,
    ) -> bool {
        let Some(expression_slot) = dense_index.expression_slot(expression) else {
            return false;
        };
        let entry = CallRouteEntry {
            expression_slot,
            route,
        };
        self.call_routes.record(entry);
        true
    }

    /// Return the authenticated Product query operation, if any.
    #[inline]
    pub fn build_operation_for_expression(
        &self,
        dense: &DenseSyntaxIndex,
        expression: ExpressionHandle,
    ) -> Option<BuildOperation> {
        match self.call_route_for_expression(dense, expression)?.kind {
            CallRouteKind::InstalledBuild(operation) => Some(operation),
            CallRouteKind::Ordinary
            | CallRouteKind::PublicOnly
            | CallRouteKind::RootPath
            | CallRouteKind::RootDescription
            | CallRouteKind::Product
            | CallRouteKind::DesignatedBuild(_)
            | CallRouteKind::CpuSupports(_)
            | CallRouteKind::DataLayout(_)
            | CallRouteKind::Requires
            | CallRouteKind::Ensures
            | CallRouteKind::Holds
            | CallRouteKind::ParameterMember(_) => None,
        }
    }

    /// Looks up the [`CallRoute`] for `expression` in O(1).
    #[inline]
    pub fn call_route_for_expression(
        &self,
        dense_index: &DenseSyntaxIndex,
        expression: ExpressionHandle,
    ) -> Option<CallRoute> {
        self.call_route_for_slot(dense_index.expression_slot(expression)?)
    }

    pub fn call_route_for_slot(&self, expression_slot: u32) -> Option<CallRoute> {
        Some(self.call_routes.lookup(expression_slot)?.route)
    }

    /// Records or updates a file-import alias entry keyed by `(importer_source, alias_name)`
    /// in O(1) amortized time.
    pub fn record_file_alias(&mut self, entry: FileAliasEntry) {
        self.file_aliases.upsert(entry);
    }

    /// Looks up a file alias scoped to `importer_source` in O(1).
    #[inline]
    pub fn file_alias(&self, importer_source: SourceId, alias_name: u32) -> Option<FileAliasEntry> {
        let key = (importer_source.0, alias_name);
        let position = self.file_aliases.find(key)?;
        Some(self.file_aliases[position])
    }

    /// Records or updates a machine overload entry keyed by `machine_symbol` in O(1) amortized time.
    pub fn record_machine_overload(&mut self, entry: MachineOverloadEntry) {
        self.machine_overloads.upsert(entry);
    }

    /// Looks up overload metadata for `machine_symbol` in O(1).
    #[inline]
    pub fn machine_overload(&self, machine_symbol: SymbolId) -> Option<MachineOverloadEntry> {
        let position = self.machine_overloads.find(machine_symbol.raw())?;
        Some(self.machine_overloads[position])
    }

    /// Returns `true` when `machine_symbol` belongs to an overload group.
    #[inline]
    pub fn is_overloaded_machine(&self, machine_symbol: SymbolId) -> bool {
        self.machine_overload(machine_symbol).is_some()
    }

    /// Appends a fail-closed resolution refusal.
    pub fn record_refusal(&mut self, refusal: ResolveRefusal) {
        self.resolve_refusals.push(refusal);
    }

    /// Returns all recorded resolution refusals in insertion order.
    #[inline]
    pub fn refusals(&self) -> &[ResolveRefusal] {
        &self.resolve_refusals
    }
}

/// A suspended description resolves a declaration and its type dependencies.
/// It has no executable body judgments. Only the member typing pass consumes it.
pub struct ResolvedMemberTypes {
    pub program: ResolvedSyntaxProgram,
    pub declarations: Vec<ItemHandle>,
}

/// Zero-copy resolved syntax program pairing a frozen [`SyntaxTrees`] with its
/// [`DenseSyntaxIndex`] and additive [`ResolvedSideTable`].
#[derive(Debug, Clone)]
pub struct ResolvedSyntaxProgram {
    pub ast: SyntaxTrees,
    pub dense_index: DenseSyntaxIndex,
    pub side_table: ResolvedSideTable,
}

impl ResolvedSyntaxProgram {
    #[cold]
    #[inline(never)]
    pub fn resolution_diagnostics(&self) -> Vec<diagnostics::Diagnostic> {
        self.side_table
            .refusals()
            .iter()
            .map(|refusal| self.resolution_diagnostic(refusal))
            .collect()
    }

    #[cold]
    #[inline(never)]
    pub fn resolution_diagnostic(&self, refusal: &ResolveRefusal) -> diagnostics::Diagnostic {
        let message = refusal
            .type_lookup
            .and_then(|lookup| self.type_lookup_message(lookup))
            .or_else(|| self.duplicate_case_message(refusal))
            .or_else(|| {
                (refusal.kind == ResolveRefusalKind::PrivateInterface)
                    .then(|| "cannot call a private machine of another package".to_owned())
            })
            .unwrap_or_else(|| format!("side-table resolution refused ({:?})", refusal.kind));
        diagnostics::Diagnostic::error(message).with_source_span(refusal.span)
    }

    #[cold]
    #[inline(never)]
    fn duplicate_case_message(&self, refusal: &ResolveRefusal) -> Option<String> {
        use syntax_trees::item::{DataMember, Item};
        if refusal.kind != ResolveRefusalKind::DuplicateMember {
            return None;
        }
        let (owner, ordinal) = self.side_table.variant_owner(refusal.existing_symbol?)?;
        let declaration =
            self.ast.root_item_handles().iter().copied().find(|&item| {
                self.side_table.item_symbol(&self.dense_index, item) == Some(owner)
            })?;
        let Item::Data(data) = self.ast.root_item(declaration) else {
            return None;
        };
        let name = self
            .ast
            .items
            .data_members(data.members)
            .iter()
            .filter_map(|member| {
                if let DataMember::Variant(variant) = member {
                    Some(&variant.name)
                } else {
                    None
                }
            })
            .nth(ordinal as usize)?;
        Some(format!(
            "`{}::{}` is declared twice",
            data.name.as_str(&self.ast),
            name.as_str(&self.ast)
        ))
    }

    #[cold]
    #[inline(never)]
    fn type_lookup_message(&self, lookup: TypeLookup) -> Option<String> {
        use syntax_trees::item::Item;
        use syntax_trees::types::TypeReferenceNode;

        let (reference, declaration) = match lookup {
            TypeLookup::Call(enclosing) => {
                let mut message = String::from(
                    "side-table resolution refused (UndeclaredIdentifier) because this call has no visible declaration in its source scope: an unknown machine name is an error wherever it appears, in a statement that never executes as in any other",
                );
                if let Some(item_handle) = enclosing
                    && let Item::Machine(machine) = self.ast.root_item(item_handle)
                {
                    let name = machine.name.as_str(&self.ast);
                    if !name.is_empty() {
                        message.push_str(&format!(" while reading the signature of `{name}`"));
                    }
                }
                return Some(message);
            }
            TypeLookup::ValueLookup(enclosing) => {
                let mut message = String::from(
                    "side-table resolution refused (UndeclaredIdentifier): this expression has no visible value declaration in its source scope",
                );
                if let Some(item_handle) = enclosing
                    && let Item::Machine(machine) = self.ast.root_item(item_handle)
                {
                    let name = machine.name.as_str(&self.ast);
                    if !name.is_empty() {
                        message.push_str(&format!(" while reading the body of `{name}`"));
                    }
                }
                return Some(message);
            }
            TypeLookup::CaseConstructorArguments => {
                return Some("constructor arguments must apply to a declared type".into());
            }
            TypeLookup::CapturedRuntimeBinding(handle) => {
                if let syntax_trees::expression::ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(handle)
                    && let Some(ident) = self
                        .ast
                        .expressions
                        .identifier_path_members(*members)
                        .first()
                {
                    return Some(format!(
                        "cannot capture enclosing runtime binding `{}`",
                        ident.as_str(&self.ast)
                    ));
                }
                return None;
            }
            TypeLookup::DuplicateLocal(stmt_handle) => {
                if let syntax_trees::statement::StatementNode::LocalData(local_handle) =
                    self.ast.statements.statement(stmt_handle)
                {
                    let local = self.ast.statements.local_data(*local_handle);
                    return Some(format!(
                        "duplicate local data `{}`: an earlier local with this name is still visible",
                        local.name.as_str(&self.ast)
                    ));
                }
                return None;
            }
            TypeLookup::StaticValueShadow(stmt_handle) => {
                if let syntax_trees::statement::StatementNode::LocalData(local_handle) =
                    self.ast.statements.statement(stmt_handle)
                {
                    let local = self.ast.statements.local_data(*local_handle);
                    return Some(format!(
                        "binding `{}` conflicts with an existing name: a static value with this name is still visible",
                        local.name.as_str(&self.ast)
                    ));
                }
                return None;
            }
            TypeLookup::ConformanceSelection {
                conformance,
                ordinal,
            } => {
                let Item::Conformance(conformance_item) = self.ast.root_item(conformance) else {
                    return None;
                };
                if let Some(syntax_trees::item::ConformanceMember::Selection {
                    declaring_trait,
                    requirement,
                    ..
                }) = self
                    .ast
                    .items
                    .conformance_members(conformance_item.members)
                    .get(ordinal as usize)
                {
                    return Some(format!(
                        "no inherited requirement slot `{}::{}`",
                        declaring_trait.as_str(&self.ast),
                        requirement.as_str(&self.ast)
                    ));
                }
                return None;
            }
            TypeLookup::Reference {
                reference,
                declaration,
            } => (reference, declaration),
            TypeLookup::ImplementationOperation(handle) | TypeLookup::DataMember(handle) => {
                let syntax_trees::expression::ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(handle)
                else {
                    return None;
                };
                let [.., owner, operation] = self.ast.expressions.identifier_path_members(*members)
                else {
                    return None;
                };
                if matches!(lookup, TypeLookup::DataMember(_)) {
                    return Some(format!(
                        "data `{}` has no member `{}`",
                        owner.as_str(&self.ast),
                        operation.as_str(&self.ast)
                    ));
                }
                return Some(format!(
                    "named implementation `{}` has no operation `{}` (UndeclaredIdentifier)",
                    owner.as_str(&self.ast),
                    operation.as_str(&self.ast)
                ));
            }
            TypeLookup::PrivateData(handle) => {
                let Item::Data(data) = self.ast.root_item(handle) else {
                    return None;
                };
                return Some(format!(
                    "type `{}` is not public to a foreign package",
                    data.name.as_str(&self.ast)
                ));
            }
            TypeLookup::PrivateInterface(handle) => {
                let name = match self.ast.root_item(handle) {
                    Item::Data(data) => &data.name,
                    Item::TypeAlias(alias) => &alias.name,
                    Item::Trait(definition) => &definition.name,
                    Item::Capability(_)
                    | Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Domain(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Use(_)
                    | Item::Machine(_) => return None,
                };
                return Some(format!(
                    "public machine exposes private declaration `{}` in its interface",
                    name.as_str(&self.ast)
                ));
            }
            TypeLookup::SomeOpeningSlot => {
                return Some("a named opening must occupy a declared `some` slot".to_owned());
            }
            TypeLookup::BuiltinSomeOpening(handle) => {
                if let TypeReferenceNode::SomeOpening(ident) =
                    self.ast.type_references.type_reference(handle)
                {
                    let name = ident.as_str(&self.ast);
                    return Some(format!(
                        "package opening type binder `{name}` is spelled like the builtin type `{name}`"
                    ));
                }
                return None;
            }
            TypeLookup::DuplicateConformanceAlias(handle) => {
                if let Item::Conformance(conformance) = self.ast.root_item(handle)
                    && let Some(alias) = &conformance.alias
                {
                    return Some(format!(
                        "ambiguous static call owner `{}`: duplicate named implementation",
                        alias.as_str(&self.ast)
                    ));
                }
                return None;
            }
            TypeLookup::AmbiguousStaticCallOwner(handle) => {
                if let syntax_trees::expression::ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(handle)
                    && let Some(owner) = self
                        .ast
                        .expressions
                        .identifier_path_members(*members)
                        .first()
                {
                    return Some(format!(
                        "ambiguous static call owner `{}`",
                        owner.as_str(&self.ast)
                    ));
                }
                return None;
            }
            TypeLookup::ConformancePrivateInterface {
                conformance,
                member_ordinal,
                declaration,
            } => {
                let declaration_name = match self.ast.root_item(declaration) {
                    Item::Data(data) => &data.name,
                    Item::TypeAlias(alias) => &alias.name,
                    Item::Trait(definition) => &definition.name,
                    Item::Capability(_)
                    | Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Domain(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Use(_)
                    | Item::Machine(_) => return None,
                };
                let owner_label = if let Item::Conformance(conf) = self.ast.root_item(conformance)
                    && let Some(member) = self
                        .ast
                        .items
                        .conformance_members(conf.members)
                        .get(member_ordinal as usize)
                {
                    let member_name = match member {
                        syntax_trees::item::ConformanceMember::Machine(member)
                        | syntax_trees::item::ConformanceMember::TraitDefault {
                            machine: member,
                            ..
                        }
                        | syntax_trees::item::ConformanceMember::Synthesized(member) => {
                            Some(member.name.as_str(&self.ast))
                        }
                        syntax_trees::item::ConformanceMember::Selection { .. } => None,
                    };
                    match (conf.alias.as_ref(), member_name) {
                        (Some(alias), Some(member)) => {
                            format!("`{}::{}` ", alias.as_str(&self.ast), member)
                        }
                        (None, Some(member)) => format!("`{member}` "),
                        _ => String::new(),
                    }
                } else {
                    String::new()
                };
                return Some(format!(
                    "public conformance member {owner_label}exposes private declaration `{}` in its interface",
                    declaration_name.as_str(&self.ast)
                ));
            }
            TypeLookup::ConformanceTrait(handle) => {
                let Item::Conformance(conformance) = self.ast.root_item(handle) else {
                    return None;
                };
                let name = conformance.trait_name.as_str(&self.ast);
                return Some(format!("unknown trait `{name}` in conformance declaration"));
            }
        };
        let missing = match self.ast.type_references.type_reference(reference) {
            TypeReferenceNode::Named(name)
            | TypeReferenceNode::Generic {
                base_name: name, ..
            } => name.as_str(&self.ast),
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => return None,
        };
        let (context, label) = match self.ast.root_item(declaration) {
            Item::Machine(machine) => ("signature", &machine.name),
            Item::Trait(definition) => ("trait", &definition.name),
            Item::Data(data) => ("data declaration", &data.name),
            Item::TypeAlias(alias) => ("", &alias.name),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_) => return None,
        };
        let label = label.as_str(&self.ast);
        if missing.is_empty() || label.is_empty() {
            return None;
        }
        let domain_hint = missing
            .contains("::")
            .then(|| {
                self.ast.roots.items.iter().find_map(|&item| {
                    if let Item::Domain(domain) = self.ast.items.item(item)
                        && domain.name.as_str(&self.ast) == missing
                    {
                        let short = missing.rsplit("::").next().unwrap_or(missing);
                        Some(format!(
                            " (to add this domain in a cast, write `as +{short}`)"
                        ))
                    } else {
                        None
                    }
                })
            })
            .flatten();
        let prefix = "this type name has no visible declaration in its source scope, and an unknown type name is an error wherever it appears: `";
        let mut message = if context.is_empty() {
            [prefix, missing, "`"].concat()
        } else {
            [
                prefix,
                missing,
                "` while reading the ",
                context,
                " of `",
                label,
                "`",
            ]
            .concat()
        };
        if let Some(hint) = domain_hint {
            message.push_str(&hint);
        }
        Some(message)
    }

    /// Moves a frozen [`SyntaxTrees`] into a [`ResolvedSyntaxProgram`] without copying
    /// any syntax nodes, pre-sizing all dense side-tables in O(1).
    pub fn from_syntax_trees(ast: SyntaxTrees) -> Self {
        let dense_index = ast.dense_index();
        let side_table = ResolvedSideTable::from_dense_index(&dense_index);
        Self {
            ast,
            dense_index,
            side_table,
        }
    }

    #[inline]
    pub fn is_ok(&self) -> bool {
        self.side_table.is_ok()
    }

    #[inline]
    pub fn bind_expression_symbol(
        &mut self,
        expression: ExpressionHandle,
        symbol: SymbolId,
    ) -> bool {
        self.side_table
            .bind_expression_symbol(&self.dense_index, expression, symbol)
    }

    #[inline]
    pub fn expression_symbol(&self, expression: ExpressionHandle) -> Option<SymbolId> {
        self.side_table
            .expression_symbol(&self.dense_index, expression)
    }

    #[inline]
    pub fn bind_type_symbol(
        &mut self,
        type_reference: TypeReferenceHandle,
        symbol: SymbolId,
    ) -> bool {
        self.side_table
            .bind_type_symbol(&self.dense_index, type_reference, symbol)
    }

    #[inline]
    pub fn type_symbol(&self, type_reference: TypeReferenceHandle) -> Option<SymbolId> {
        self.side_table
            .type_symbol(&self.dense_index, type_reference)
    }

    #[inline]
    pub fn bind_item_symbol(&mut self, item: ItemHandle, symbol: SymbolId) -> bool {
        self.side_table
            .bind_item_symbol(&self.dense_index, item, symbol)
    }

    #[inline]
    pub fn item_symbol(&self, item: ItemHandle) -> Option<SymbolId> {
        self.side_table.item_symbol(&self.dense_index, item)
    }

    #[inline]
    pub fn unique_item_for_symbol(&self, symbol: SymbolId) -> Option<ItemHandle> {
        self.side_table.unique_item_for_symbol(&self.ast, symbol)
    }

    #[inline]
    pub fn has_root_item_for_symbol(&self, symbol: SymbolId) -> bool {
        self.side_table.has_root_item_for_symbol(symbol)
    }

    #[inline]
    pub fn bind_local_symbol(&mut self, statement: StatementHandle, symbol: SymbolId) -> bool {
        self.side_table
            .bind_local_symbol(&self.dense_index, statement, symbol)
    }

    #[inline]
    pub fn local_symbol(&self, statement: StatementHandle) -> Option<SymbolId> {
        self.side_table.local_symbol(&self.dense_index, statement)
    }

    #[inline]
    pub fn record_call_route(&mut self, expression: ExpressionHandle, route: CallRoute) -> bool {
        self.side_table
            .record_call_route(&self.dense_index, expression, route)
    }

    #[inline]
    pub fn call_route_for_expression(&self, expression: ExpressionHandle) -> Option<CallRoute> {
        self.side_table
            .call_route_for_expression(&self.dense_index, expression)
    }
}
