// Support module for `lowered-program`: defines `Elaboration` and the
// per-machine source correspondence (`MachineSources`) linking lowered
// identities back to authored spans for publication and diagnostics only.
// Source handles never feed proof facts or execution authority.

use crate::CheckTables;
use crate::names::MachineNames;
use arena::IdTable;
use semantic_vocabulary::{
    BlockId, DomainSemanticId, EdgeId, MachineId, ObligationId, OperationId, StructuralTypeId,
};
use symbols::SymbolHandle;
use terminal_psi::TerminalModule;

/// Where one lowered construct came from. A construct that lowering made with
/// no authored counterpart says so and why; it never borrows a neighbouring
/// construct's position (`wiki/drafts/designs/stage_trust.md`: "Pointing back
/// to source never guesses").
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceOrigin {
    Authored(source_text::SourceSpan),
    Unpositioned(Unpositioned),
}

/// Why a lowered construct has no source position.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unpositioned {
    /// The authored typed-tree node carries an empty span.
    SpanAbsent,
    /// The machine's entry block.
    MachineEntry,
    /// The block that evaluates the right operand of `&&` or `||`.
    ShortCircuitRight,
    /// The join block of `&&` or `||` and the jump into it.
    ShortCircuitJoin,
    /// The block a guarded arm falls through to when its guard is false.
    DispatchContinuation,
    /// The join block of a value-position `match` and the jumps into it.
    MatchJoin,
    /// The head block of one member of a call component lowered as a loop.
    LoopHead,
    /// The Unit completion after a unit machine's last statement.
    ImplicitReturn,
    /// The block a call continues in after the edge that retires the homes
    /// of the record arguments it consumed.
    ArgumentRetirement,
    /// A stored reference descriptor's last-use disposition.
    ReferenceLastUse,
    /// Forwarding call inside a conformance check.
    ConformanceWitness,
}

impl SourceOrigin {
    pub fn span(self) -> Option<source_text::SourceSpan> {
        match self {
            Self::Authored(span) => Some(span),
            Self::Unpositioned(_) => None,
        }
    }

    pub fn of(span: source_text::SourceSpan) -> Self {
        if span.span.start < span.span.end {
            Self::Authored(span)
        } else {
            Self::Unpositioned(Unpositioned::SpanAbsent)
        }
    }

    pub fn authored_span(self) -> Option<source_text::SourceSpan> {
        match self {
            Self::Authored(span) => Some(span),
            Self::Unpositioned(_) => None,
        }
    }
}

/// The source construct whose predicate an arrival must establish.
/// The invariant carries the proposition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EstablishedCondition {
    /// Each incoming assembly edge must prove the destination block's authored precondition.
    AssemblyBlockEntry(Box<str>),
    /// Every remaining arrival must satisfy the last authored guard.
    DispatchCoverage,
    /// `value as +D` for a domain with predicates
    /// (`wiki/spec/language/domains.md`, "Domain-only casts": "Has
    /// predicates | Prove them for this value."). Holds the domain's stated
    /// requirement, such as "domain `u64::D` requires `self > 0`".
    DomainMembership(Box<str>),
    /// A float narrowing whose result must equal its operand exactly. Holds
    /// the stated condition, such as "the float value is exactly
    /// representable in f32".
    ExactRepresentation(Box<str>),
    /// An atomic read-modify-write installs a resident that must stay in the
    /// cell's domains for every prior value the cell can hold
    /// (`wiki/spec/language/concurrency.md`, "Atomic operations"). Holds
    /// the domain's stated requirement.
    AtomicResident(Box<str>),
    /// The normalized measure must lie inside its declared interval.
    RankRange,
    /// A recursive IncreasingTo transfer must preserve the declared bound.
    FixedRankBound,
    /// A ranked non-tail recursive call must strictly decrease its measure.
    RankDecrease,
}

/// Compact 12-byte on-slab representation of [`SourceOrigin`] (`2.67Ã—` smaller
/// than the 32-byte `usize`-based enum). Fails closed if any source index or
/// byte offset overflows `u32`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct CompactSourceOrigin {
    source_or_tag: u32, // `u32::MAX` denotes `Unpositioned`; otherwise `SourceId`.
    start: u32,         // Byte offset or `Unpositioned` discriminant.
    end: u32,           // Exclusive byte offset (0 when `Unpositioned`).
}

const _: () = assert!(std::mem::size_of::<CompactSourceOrigin>() == 12);

impl Unpositioned {
    const fn to_tag(self) -> u32 {
        match self {
            Self::SpanAbsent => 0,
            Self::MachineEntry => 1,
            Self::ShortCircuitRight => 2,
            Self::ShortCircuitJoin => 3,
            Self::DispatchContinuation => 4,
            Self::MatchJoin => 5,
            Self::LoopHead => 6,
            Self::ImplicitReturn => 7,
            Self::ArgumentRetirement => 8,
            Self::ReferenceLastUse => 9,
            Self::ConformanceWitness => 10,
        }
    }

    const fn from_tag(tag: u32) -> Self {
        match tag {
            0 => Self::SpanAbsent,
            1 => Self::MachineEntry,
            2 => Self::ShortCircuitRight,
            3 => Self::ShortCircuitJoin,
            4 => Self::DispatchContinuation,
            5 => Self::MatchJoin,
            6 => Self::LoopHead,
            7 => Self::ImplicitReturn,
            8 => Self::ArgumentRetirement,
            9 => Self::ReferenceLastUse,
            10 => Self::ConformanceWitness,
            _ => panic!("invalid CompactSourceOrigin unpositioned tag"),
        }
    }
}

impl CompactSourceOrigin {
    fn from_origin(origin: SourceOrigin) -> Self {
        match origin {
            SourceOrigin::Authored(span) => {
                let source_raw = u32::try_from(span.source_id.0).expect("source id fits in u32");
                assert!(
                    source_raw != u32::MAX,
                    "source id reserved sentinel overflow"
                );
                let start = u32::try_from(span.span.start).expect("source span start fits in u32");
                let end = u32::try_from(span.span.end).expect("source span end fits in u32");
                Self {
                    source_or_tag: source_raw,
                    start,
                    end,
                }
            }
            SourceOrigin::Unpositioned(reason) => Self {
                source_or_tag: u32::MAX,
                start: reason.to_tag(),
                end: 0,
            },
        }
    }

    const fn into_origin(self) -> SourceOrigin {
        if self.source_or_tag == u32::MAX {
            SourceOrigin::Unpositioned(Unpositioned::from_tag(self.start))
        } else {
            SourceOrigin::Authored(source_text::SourceSpan {
                source_id: source_text::SourceId(self.source_or_tag as usize),
                span: source_text::Span {
                    start: self.start as usize,
                    end: self.end as usize,
                },
            })
        }
    }
}

/// Wave-packed dense 1-based column of compact 12-byte [`SourceOrigin`] rows.
/// Builds in a flat `Vec<CompactSourceOrigin>` and consolidates across 512-machine
/// waves into a single shared `Arc<Box<[CompactSourceOrigin]>>` slab with
/// copy-on-write detach on mutation.
#[derive(Debug, Clone)]
pub struct SourceOriginColumn<Id> {
    storage: SourceOriginStorage,
    marker: std::marker::PhantomData<Id>,
}

#[derive(Debug, Clone)]
enum SourceOriginStorage {
    Building(Vec<CompactSourceOrigin>),
    Packed {
        slab: std::sync::Arc<Box<[CompactSourceOrigin]>>,
        start: u32,
        len: u32,
    },
}

impl<Id> Default for SourceOriginColumn<Id> {
    fn default() -> Self {
        Self {
            storage: SourceOriginStorage::Building(Vec::new()),
            marker: std::marker::PhantomData,
        }
    }
}

impl<Id: arena::NumericId> SourceOriginColumn<Id> {
    fn as_compact_slice(&self) -> &[CompactSourceOrigin] {
        match &self.storage {
            SourceOriginStorage::Building(rows) => rows.as_slice(),
            SourceOriginStorage::Packed { slab, start, len } => {
                let start = *start as usize;
                &slab[start..start + *len as usize]
            }
        }
    }

    fn edit(&mut self) -> &mut Vec<CompactSourceOrigin> {
        match &mut self.storage {
            SourceOriginStorage::Building(_) => {}
            SourceOriginStorage::Packed { slab, start, len } => {
                let start = *start as usize;
                let rows = slab[start..start + *len as usize].to_vec();
                self.storage = SourceOriginStorage::Building(rows);
            }
        }
        let SourceOriginStorage::Building(rows) = &mut self.storage else {
            unreachable!("detached source origin column")
        };
        rows
    }

    pub fn is_packed(&self) -> bool {
        match &self.storage {
            SourceOriginStorage::Packed { .. } => true,
            SourceOriginStorage::Building(rows) => rows.is_empty() && rows.capacity() == 0,
        }
    }

    pub fn len(&self) -> usize {
        self.as_compact_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.as_compact_slice().is_empty()
    }

    #[inline]
    pub fn get(&self, identity: Id) -> Option<SourceOrigin> {
        let index = usize::try_from(identity.get().checked_sub(1)?).ok()?;
        self.as_compact_slice()
            .get(index)
            .map(|entry| entry.into_origin())
    }

    pub fn row(
        &self,
        identity: Id,
        machine: MachineId,
        concerns: crate::Construct,
    ) -> crate::Checked<SourceOrigin> {
        self.get(identity).ok_or_else(|| crate::Refusal {
            reason: crate::RefusalReason::ForeignIdentity,
            site: crate::RefusalSite::Machine(machine, concerns),
            source_span: None,
            detail: Box::from("identity is past the end of this machine's table"),
            obligation: None,
        })
    }

    pub fn push(&mut self, origin: SourceOrigin) -> Id {
        let rows = self.edit();
        rows.push(CompactSourceOrigin::from_origin(origin));
        Id::new(u64::try_from(rows.len()).expect("source origin column identity fits in u64"))
            .expect("pushed identity is nonzero")
    }

    pub fn iter(&self) -> impl Iterator<Item = (Id, SourceOrigin)> + '_ {
        self.as_compact_slice()
            .iter()
            .enumerate()
            .map(|(index, entry)| {
                (
                    Id::new(
                        u64::try_from(index + 1)
                            .expect("source origin column identity fits in u64"),
                    )
                    .expect("identity is nonzero"),
                    entry.into_origin(),
                )
            })
    }

    pub fn map<U>(&self, mut transform: impl FnMut(Id, SourceOrigin) -> U) -> IdTable<Id, U> {
        IdTable::from_rows(self.iter().map(|(id, origin)| (id, transform(id, origin))))
            .expect("source origin column yields dense identities")
    }

    pub fn compact(&mut self) {
        if let SourceOriginStorage::Building(rows) = &mut self.storage {
            let count = rows.len();
            let cap = rows.capacity();
            if cap >= 16 && cap > count + count / 8 {
                rows.shrink_to_fit();
            }
        }
    }

    pub fn pack_wave<'a>(columns: impl Iterator<Item = &'a mut Self>)
    where
        Id: 'a,
    {
        let mut columns: Vec<_> = columns.collect();
        if columns.iter().all(|column| column.is_packed()) {
            return;
        }
        let total: usize = columns.iter().map(|column| column.len()).sum();
        if total == 0 {
            for column in columns {
                column.storage = SourceOriginStorage::Building(Vec::new());
            }
            return;
        }
        let mut rows = Vec::with_capacity(total);
        let mut ranges: Vec<(u32, u32)> = Vec::with_capacity(columns.len());
        for column in &mut columns {
            let slice = column.as_compact_slice();
            let start = u32::try_from(rows.len()).expect("source origin wave slab fits in u32");
            let len = u32::try_from(slice.len()).expect("source origin len fits in u32");
            rows.extend_from_slice(slice);
            ranges.push((start, len));
            column.storage = SourceOriginStorage::Building(Vec::new());
        }
        let slab = std::sync::Arc::new(rows.into_boxed_slice());
        for (column, (start, len)) in columns.into_iter().zip(ranges) {
            if len > 0 {
                column.storage = SourceOriginStorage::Packed {
                    slab: std::sync::Arc::clone(&slab),
                    start,
                    len,
                };
            }
        }
    }
}

/// One machine's source correspondence: one row per lowered identity, indexed
/// by that identity and minted in lockstep with it.
#[derive(Debug, Clone, Default)]
pub struct MachineSources {
    pub blocks: SourceOriginColumn<BlockId>, // Minted in lockstep with `TerminalMachine::blocks`.
    pub operations: SourceOriginColumn<OperationId>, // Minted in lockstep with lowered operations.
    pub edges: SourceOriginColumn<EdgeId>,   // Minted in lockstep with `MachineTables::edges`.
    pub obligations: SourceOriginColumn<ObligationId>, // Minted in lockstep with `MachineTables::obligations`.
    /// The authored callee token for an emitted call or folded tail call.
    /// Operation and edge origins keep the entire call for other diagnostics.
    pub call_targets: Vec<(terminal_psi::CallSite, source_text::SourceSpan)>,
    /// The member of the call component each loop head stands for, in
    /// block order (`lower`, `component`). The lowered form does not say
    /// which machine's body a head begins; a diagnostic about an arrival
    /// names it as the callee.
    pub heads: Vec<(BlockId, MachineId)>,
    /// Each cast that must establish a predicate continues in this block.
    /// Lowering retains its stated requirement for diagnostics; the lowered
    /// form carries the actual invariant and owes it on every arrival.
    pub predicate_establishments: Vec<(BlockId, EstablishedCondition)>,
    /// The statements lowering left out because the call before them never
    /// returns, one row per such call (`lower`, `body`). The lowered form
    /// holds nothing of them, so the advisory warning about them is read
    /// from here (`Elaboration::unreachable_statements`).
    pub unreachable: Vec<Unreachable>,
    /// Each authored transition or value-`match` arm that only some
    /// arrivals take, one row per arm (`lower`, `statement` and
    /// `match_value`). Whether an arm can be arrived at is
    /// the checker's question; the lowered form does not say which blocks
    /// begin an authored arm, so the advisory warning about an arm no
    /// arrival can take is read from here.
    pub branches: Vec<Branch>,
    /// Each authored `_` arm of a dispatch over a sum whose every declared
    /// case an earlier arm names (`lower`, `select`). No arrival takes such
    /// an arm, so lowering leaves it out, and the advisory warning about it
    /// is read from here (`Elaboration::dead_wildcards`).
    pub dead_wildcards: Vec<SourceOrigin>,
}

fn shrink_vec<T>(vec: &mut Vec<T>) {
    let len = vec.len();
    let cap = vec.capacity();
    if cap >= 16 && cap > len + len / 8 {
        vec.shrink_to_fit();
    }
}

fn rehome_program_vec<T>(items: &mut Vec<T>) {
    if items.is_empty() {
        if items.capacity() != 0 {
            *items = Vec::new();
        }
        return;
    }
    let mut moved = Vec::with_capacity(items.len());
    moved.append(items);
    *items = moved;
}

impl MachineSources {
    pub fn compact(&mut self) {
        self.blocks.compact();
        self.operations.compact();
        self.edges.compact();
        self.obligations.compact();
        shrink_vec(&mut self.call_targets);
        shrink_vec(&mut self.heads);
        shrink_vec(&mut self.predicate_establishments);
        shrink_vec(&mut self.unreachable);
        shrink_vec(&mut self.branches);
        shrink_vec(&mut self.dead_wildcards);
    }

    pub fn rehome_auxiliary_vecs(&mut self) {
        rehome_program_vec(&mut self.call_targets);
        rehome_program_vec(&mut self.heads);
        rehome_program_vec(&mut self.predicate_establishments);
        for (_, condition) in &mut self.predicate_establishments {
            match condition {
                EstablishedCondition::AssemblyBlockEntry(text)
                | EstablishedCondition::DomainMembership(text)
                | EstablishedCondition::ExactRepresentation(text)
                | EstablishedCondition::AtomicResident(text) => {
                    *text = Box::from(text.as_ref());
                }
                EstablishedCondition::DispatchCoverage
                | EstablishedCondition::RankRange
                | EstablishedCondition::FixedRankBound
                | EstablishedCondition::RankDecrease => {}
            }
        }
        rehome_program_vec(&mut self.unreachable);
        rehome_program_vec(&mut self.branches);
        rehome_program_vec(&mut self.dead_wildcards);
    }

    pub fn is_packed(&self) -> bool {
        self.blocks.is_packed()
            && self.operations.is_packed()
            && self.edges.is_packed()
            && self.obligations.is_packed()
    }

    pub fn pack_wave(machines: &mut [Self]) {
        if machines.is_empty() || machines.iter().all(Self::is_packed) {
            return;
        }
        SourceOriginColumn::pack_wave(machines.iter_mut().map(|machine| &mut machine.blocks));
        SourceOriginColumn::pack_wave(machines.iter_mut().map(|machine| &mut machine.operations));
        SourceOriginColumn::pack_wave(machines.iter_mut().map(|machine| &mut machine.edges));
        SourceOriginColumn::pack_wave(machines.iter_mut().map(|machine| &mut machine.obligations));
        for machine in machines {
            machine.rehome_auxiliary_vecs();
        }
    }
}

/// One authored arm of a transition or a value `match`, and where control
/// decides to take it.
/// `wiki/spec/language/state_contracts.md`, "Unreachable branches": "issue an
/// unreachable-branch warning when an authored branch contradicts its
/// machine's entry contract or established source facts independent of
/// specialization. The diagnostic identifies the branch condition and the
/// conflicting premises". `block` is the arm's first block, which the edge
/// of `decided_in`'s conditional alone enters, so the facts known at its
/// entry are the facts before the branch with its condition added; `arm`
/// is the authored arm and `condition` the guard that decides it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Branch {
    pub block: BlockId,
    pub decided_in: BlockId,
    pub arm: SourceOrigin,
    pub condition: SourceOrigin,
}

/// Executable statements written after a call that never returns.
/// `wiki/spec/language/state_contracts.md`, "Statements after a call that
/// never returns": "the call has no normal successor. Executable statements
/// written after it on that path are unreachable, not inherently erroneous".
/// `statement` is the first of them and `call` the call before it: "Issue
/// one advisory warning at the first unreachable executable statement, with
/// a note locating the call that prevents continuation, not one per
/// following statement."
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Unreachable {
    pub statement: SourceOrigin,
    pub call: SourceOrigin,
}

/// Requirement supplied by a chosen provider and the machine implementing it.
/// `provider` and `requirement` identify declarations in the checked source.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SuppliedRequirement {
    pub numeric: Option<language_core::float_operations::CheckedFloatMachine>,
    pub provider: SymbolHandle,
    pub requirement: SymbolHandle,
    pub machine: MachineId,
}

/// Binds a source type parameter to its generic storage type and multiplicity;
/// the checker maps symbolic rows back to this context.
#[derive(Debug, Clone)]
pub struct GenericStorageBinding {
    pub parameter: SymbolHandle,
    pub ordinal: u32,
    pub storage: StructuralTypeId,
    pub identity: Box<str>,
    pub multiplicity: terminal_psi::StructuralMultiplicity,
}

/// Exact domain application: `declaration` owns the family and routes, while
/// `identity` distinguishes its base type and index arguments.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DomainInstance {
    pub declaration: SymbolHandle,
    pub identity: semantic_vocabulary::SemanticDomainId,
}

impl DomainInstance {
    /// Coordinate order of source domain sets within this compilation.
    pub const fn coordinates(self) -> (u32, u32, u32) {
        (
            self.declaration.arena_index(),
            self.declaration.generation(),
            self.identity.0,
        )
    }
}

/// The source application assigned a semantic domain in this module. The label is
/// for diagnostics. A package review compares the exact application.
#[derive(Debug, Clone)]
pub struct DomainSource {
    pub application: DomainInstance,
    pub label: Box<str>,
}

/// Source declaration and body backing a conservative conformance check call.
#[derive(Debug, Clone)]
pub struct RootWitnessCallee {
    pub requirement: MachineId,
    pub body: MachineId,
    pub declaration: Option<terminal_psi::CheckedMachineDeclaration>,
}

/// The installed Build protocol member selected during lowering. Publication
/// joins this fact to the actual operations of the checked invocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum BuildRequestOperation {
    /// Send the borrowed bytes to the fixed peer supplied by this invocation.
    SendDatagram,
    ReceiveDatagram,
    /// Launch a granted executable by its canonical logical path.
    LaunchProgram,
    ArtifactOnly,
    InheritNetwork,
    DelegateProgram,
    RemapDirectory,
    PathDependency,
    BundledDependency,
    GitDependency,
    InputBinding,
    AddBinding,
    ExtendReach,
    ExtendWorkspace,
    CopyBytes,
    PrepareDependency,
    ValidateDependency,
    ValidateBinding,
    LogLine,
    ConfigureTestFixture,
    ConfigureTestEngine,
    ConfigureTestTag,
    SandboxWrite,
}

impl BuildRequestOperation {
    pub fn configures_test_group(self) -> bool {
        matches!(
            self,
            Self::ConfigureTestFixture | Self::ConfigureTestEngine | Self::ConfigureTestTag
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum TerminalBuildFilesystemOperation {
    ResolveSource,
    ResolveOutput,
    Require,
    CanComplete,
    Complete,
    Fail,
    RequiredPath,
    ReadAll,
    WriteAll,
    CreateDirectory,
    MapDirectory,
    ForwardDirectory,
    OpenFile,
    ReadFile,
    CloseFile,
    MemoryCreate,
    MemoryWrite,
    MemoryRead,
    MemoryIntoView,
    MemoryBorrowView,
    MemoryBorrowMutableView,
    DirectoryView,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum TerminalBuildQueryOperation {
    Entry,
    Schema,
    Provider,
    SchemaPath,
    ProviderPath,
    Parameter,
    Field,
    Case,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuildProtocolOperation {
    Selection(language_core::build_protocol::SelectionProtocolOperation),
    Filesystem(TerminalBuildFilesystemOperation),
    Query(TerminalBuildQueryOperation),
    Unknown,
}

impl TerminalBuildQueryOperation {
    pub const fn requires_named_source(self) -> bool {
        self.declaration_operation().is_some()
    }

    pub const fn declaration_operation(
        self,
    ) -> Option<language_core::build_operations::BuildOperation> {
        use language_core::build_operations::BuildOperation;
        match self {
            Self::Parameter => Some(BuildOperation::ParameterDescription),
            Self::Field => Some(BuildOperation::FieldDescription),
            Self::Case => Some(BuildOperation::CaseDescription),
            Self::Entry | Self::Schema | Self::Provider | Self::SchemaPath | Self::ProviderPath => {
                None
            }
        }
    }
}

impl BuildProtocolOperation {
    /// Called only for a signature authenticated as a member of the installed prelude.
    pub fn installed(owner: &str, member: &str) -> Option<Self> {
        use language_core::build_protocol::SelectionProtocolOperation as Selection;
        let operation = match owner {
            language_core::build_protocol::SELECTION_PROTOCOL => [
                Selection::Prepare,
                Selection::PrepareTests,
                Selection::AwaitProvider,
                Selection::Bind,
                Selection::BindDescription,
                Selection::BindNative,
                Selection::ExportNative,
                Selection::Select,
                Selection::SelectProvider,
                Selection::SelectProviderOption,
                Selection::RegisterTestGroup,
                Selection::Exclude,
                Selection::DescribeParameter,
                Selection::DescribeField,
                Selection::DescribeCase,
                Selection::DescribeService,
                Selection::EnableUnsafe,
            ]
            .into_iter()
            .find(|operation| operation.requirement_name() == member)
            .map(Self::Selection),
            "BuildFilesystemOperations" => {
                map_build_filesystem_operation(member).map(Self::Filesystem)
            }
            "BuildProductOperations" => map_build_query_operation(member).map(Self::Query),
            _ => return None,
        };
        Some(operation.unwrap_or(Self::Unknown))
    }
}

fn map_build_filesystem_operation(name: &str) -> Option<TerminalBuildFilesystemOperation> {
    use self::TerminalBuildFilesystemOperation as Operation;
    Some(match name {
        "forward_directory" => Operation::ForwardDirectory,
        "map_directory" => Operation::MapDirectory,
        "resolve_source" => Operation::ResolveSource,
        "resolve_output" => Operation::ResolveOutput,
        "require" => Operation::Require,
        "can_complete" => Operation::CanComplete,
        "complete" => Operation::Complete,
        "fail" => Operation::Fail,
        "required_path" => Operation::RequiredPath,
        _ => return None,
    })
}

fn map_build_query_operation(name: &str) -> Option<TerminalBuildQueryOperation> {
    use self::TerminalBuildQueryOperation as Query;
    Some(match name {
        "entry" => Query::Entry,
        "schema" => Query::Schema,
        "provider" => Query::Provider,
        "schema_path" => Query::SchemaPath,
        "provider_path" => Query::ProviderPath,
        _ => return None,
    })
}

/// Package review inspects an entryless declaration inventory. It can
/// neither issue invocation code nor stand in for program publication.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PublicationPurpose {
    Program,
    PackageReview,
}

/// Source attribution belongs to the resolved Calling parent, never to
/// the display spelling of the inheriting service.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallingOrigin {
    pub calling_trait: symbols::SymbolHandle,
    pub span: source_text::SourceSpan,
    pub path: Box<str>,
    pub line: u32,
    pub column: u32,
}

#[derive(Clone, Debug)]
pub struct LoweredCallingPolicyRequest {
    pub request: terminal_psi::CallingPolicyRequest,
    pub origin: Option<CallingOrigin>,
}

/// Result of elaborating a compilation's entries, Build selections, subject
/// declarations, and transitive callees.
#[derive(Debug, Clone)]
pub struct Elaboration {
    pub purpose: PublicationPurpose,
    /// Proof-only conformance root for an installation-bound requirement.
    /// Known reach is checked now; abstract child rows are checked against the
    /// selected provider at installation. Never exported as executable.
    pub installation_bound_refinement: Option<MachineId>,
    /// Unsealed module (no proof fields or evidence), holding only referenced
    /// and subject-declared record types. Under `elaborate`, each machine also
    /// records its typed-tree declaration identity (`declare`).
    pub module: TerminalModule,
    /// Checking tables per machine, in module identity order.
    pub tables: CheckTables,
    pub sources: crate::CheckingRows<MachineId, MachineSources>,
    /// Boundary requirement lowered by each `BoundaryMachineId` (empty for raw
    /// bodies). Publication uses this to recognize toolchain Build protocol calls.
    pub boundaries: IdTable<semantic_vocabulary::BoundaryMachineId, SymbolHandle>,
    /// Boundary slot trait or top-level requirement owning each
    /// `BoundaryMachineId` (for inherited requirements, names the boundary slot).
    pub boundary_owners: IdTable<semantic_vocabulary::BoundaryMachineId, SymbolHandle>,
    /// File labels for diagnostics only, independent of callable and ABI identity.
    pub boundary_files: Vec<(semantic_vocabulary::BoundaryMachineId, Box<str>)>,
    /// Source spellings of closed data declarations for Build result readback.
    /// Ordered by structural type. Generic applications and generated storage keep their full label.
    pub build_record_names: Vec<(semantic_vocabulary::StructuralTypeId, Box<str>)>,
    /// Authored data names in structural ID order for transient source inspection.
    pub record_spans: Vec<(
        semantic_vocabulary::StructuralTypeId,
        source_text::SourceSpan,
    )>,
    /// Sparse, in increasing boundary ID order. An ordinary boundary, including
    /// a user declaration with the same name, contributes no host authority.
    pub build_protocol_boundaries: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        BuildProtocolOperation,
    )>,
    pub build_request_boundaries: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        BuildRequestOperation,
    )>,
    /// Diagnostic names for each machine's constructs (empty under `lower_bodies`).
    pub names: crate::CheckingRows<MachineId, MachineNames>,
    /// Diagnostic-only source clause indices for each callable's canonical requirements.
    pub callable_requires_origins:
        IdTable<semantic_vocabulary::CallableContractId, Vec<Option<usize>>>,
    /// Diagnostic-only source clause indices for each data type's canonical `requires`.
    pub data_type_requires_origins:
        Vec<(semantic_vocabulary::StructuralTypeId, Vec<Option<usize>>)>,
    /// Diagnostic-only authored clause indices for `DataDomain` obligations
    /// whose canonical index differs from authored source order.
    pub data_requires_origins: Vec<(MachineId, semantic_vocabulary::OperationId, u32, u32)>,
    /// Authored application lowered by each semantic domain.
    pub domain_sources: IdTable<DomainSemanticId, DomainSource>,
    /// Source span of the `Calling<Policy>` relationship for each published
    /// calling-policy request declaration.
    pub calling_relationship_spans:
        Vec<(terminal_psi::TerminalIdentityIndex, source_text::SourceSpan)>,
    /// Typed-tree machine elaborated by each `MachineId` (starting at 1).
    pub machines: IdTable<MachineId, SymbolHandle>,
    /// Private checked helpers in the subject that omitted `requires`. Their
    /// inferred preconditions become call-site requirements before checking.
    /// Explicit `requires true`, entries, providers, and requirements are excluded.
    pub private_inputs: Vec<MachineId>,
    /// Private checked helpers in the subject that cannot be entered directly
    /// from outside the package (regardless of whether they wrote `requires`).
    pub private_helpers: Vec<MachineId>,
    /// Bodyless requirement entries for rigid machine parameters of a generic
    /// check form (`lower_generic`). Empty for concrete modules; modules with
    /// any entry here are never sealed, encoded, or run (generics.md: "Generic
    /// bodies use the abstract requirement envelope").
    pub requirements: Vec<MachineId>,
    /// Conformance requirement and concrete Product machine; modular calls may
    /// drop the body's narrower write frame only when this compilation checks
    /// that body under the same input contract.
    pub root_witness_callees: Vec<RootWitnessCallee>,
    /// Authored ceilings of abstract interfaces (keeping omission distinct from
    /// an explicit empty list). Concrete modules publish full envelopes.
    pub requirement_ceilings: IdTable<MachineId, crate::contracts::RequirementCeilings>,
    /// Calls through an implementation parameter closed by a static application.
    pub selections: Vec<Selected>,
    /// Generic helper applications lowered in this check form. Checked normally
    /// here while separate forms check each template universally; these grant
    /// no unchecked guarantees.
    pub applications: Vec<MachineId>,
    /// Count of trailing rigid value-parameter formals (`const Units: u64`) per
    /// machine in a generic check form; callers never pass them. Zero in
    /// concrete modules and empty without typed trees.
    pub value_parameters: IdTable<MachineId, usize>,
    /// Static source binders quantified by this check form, including unused
    /// ones (not runtime formals). Nonempty lists cannot be published.
    pub generic_binders: Vec<SymbolHandle>,
    pub generic_storage: Vec<GenericStorageBinding>,
    /// Nominal applications under open call const inputs; checking-only, never
    /// executable.
    pub nominal_types: Vec<(MachineId, StructuralTypeId)>,
    pub nominal_calls: Vec<terminal_psi::generic_calls::NominalCallType>,
    /// Literal bindings for a requirement's value parameters in declaration
    /// order (`Step::apply::<7>(x)`). Empty for other machines and without typed trees.
    pub value_arguments: IdTable<MachineId, Vec<semantic_vocabulary::ScalarTerm>>,
    /// Generic declarations in the subject (including data predicates) that
    /// must be checked separately (`elaborate_generic_forms`). Stage-04
    /// specializations appear as concrete machines in this module. Empty outside
    /// `elaborate`.
    pub generic_templates: Vec<SymbolHandle>,
    /// Implementation-to-requirement bindings declared by the subject; each
    /// requires its own refinement proof (`elaborate_witness`). Empty outside
    /// `elaborate`.
    pub conformance_witnesses: Vec<ConformanceWitness>,
    /// Machine supplying each chosen provider requirement (`Compilation::supplies`),
    /// in supply order. One module can hold multiple providers across targets,
    /// so consumers look up by `(provider, requirement)`. Empty outside `elaborate`.
    pub supplied: Vec<SuppliedRequirement>,
    /// Source-declared provider candidates waiting for body and refinement
    /// proofs; catalog formation publishes them only after all checks pass.
    pub provider_candidate_intents: Vec<terminal_psi::ProviderCandidateConformance>,
    /// Closed conformances for isolated boundary-requirement and generic
    /// check-form modules, so domain-issuance checks work without fake rows.
    pub witness_boundary_conformances: Vec<terminal_psi::ClosedConformanceApplication>,
    /// Machines without a declaration identity and why (`declare`); checked
    /// normally but never published. Empty outside `elaborate`.
    pub undeclared: Vec<(MachineId, &'static str)>,
    /// Operational envelopes for undeclared check frames, ordered by machine
    /// ID. Checking inputs only, never executable declarations.
    pub check_form_envelopes: Vec<terminal_psi::TerminalMachineEnvelope>,
    /// Callback requirements and applications used to reconstruct generic
    /// reach. Checking inputs only, never executable closures.
    pub static_reach_parameters: Vec<terminal_psi::static_reach::StaticReachParameter>,
    pub static_reach_applications: Vec<terminal_psi::static_reach::StaticReachApplication>,
    pub static_reach_summaries: Vec<terminal_psi::static_reach::StaticReachSummary>,
    pub generic_callable_declarations: Vec<crate::contracts::GenericCallableDeclaration>,
    /// Normalized reach checks built before Terminal checking; source links
    /// are for diagnostics only.
    pub reach: crate::contracts::ServiceReach,
    pub external_provider_candidates: Vec<crate::contracts::ExternalProviderCandidate>,
    pub static_schemas: Vec<crate::contracts::StaticSchemaQuestion>,
    pub static_conformances: Vec<crate::contracts::StaticConformanceQuestion>,
    /// Diagnostic metadata only; the module owns predicate bodies and formals,
    /// and these rows never affect arithmetic proofs.
    pub predicate_sources: Vec<PredicateSource>,
    /// Source calls unfolded while reading a declaration; their preconditions
    /// are checked even when the result is discarded.
    pub clause_applications: Vec<ClauseApplications>,
    /// Build selection operands lowered alongside `BuildBindingOperations`
    /// boundary calls so Stage 07 populates `TerminalBuildBindings` without
    /// retaining frontend AST tables.
    pub build_selection_calls: Vec<LoweredBuildSelectionCall>,
    pub calling_policy_requests: Vec<LoweredCallingPolicyRequest>,
    /// Selected static callback bound violations detected during specialization lowering.
    pub callback_bound_violations: Vec<(MachineId, Option<source_text::SourceSpan>, Box<str>)>,
    /// Diagnostic-only file-qualified display names for lowered boundary callables
    /// (e.g. `main.omg::Mark::read`), sorted by `BoundaryMachineId`. Never used as
    /// semantic or wire identities.
    pub boundary_display_names: Vec<(semantic_vocabulary::BoundaryMachineId, Box<str>)>,
}

/// Source-free Build selection payload carried from Stage 05 lowering to Stage 07 publication.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoweredBuildSelection {
    Exclusion {
        source_span: source_text::SourceSpan,
        selecting_machine: source_text::SourceSpan,
        vocabulary: LoweredExclusionVocabulary,
    },
    /// A typed Product declaration query with no runtime value operands.
    Description {
        operation: language_core::build_operations::BuildOperation,
        boundary: semantic_vocabulary::BoundaryMachineId,
        source_span: source_text::SourceSpan,
        selecting_machine: source_text::SourceSpan,
        operand_span: source_text::SourceSpan,
        path: Box<str>,
        operand: Option<LoweredBuildOperand>,
    },
    Entry {
        source_span: source_text::SourceSpan,
        slot: Box<str>,
        implementation: Box<str>,
        delegated: bool,
    },
    Declaration {
        operation: language_core::build_operations::BuildOperation,
        source_span: source_text::SourceSpan,
        operands: std::sync::Arc<[LoweredBuildOperand]>,
        readiness_service: Option<semantic_vocabulary::ServiceId>,
        native_author: Option<std::sync::Arc<LoweredNativeAuthor>>,
        selecting_machine: source_text::SourceSpan,
        locator: Option<LoweredNativeLocator>,
    },
    DescribeService {
        source_span: source_text::SourceSpan,
        service_path: Box<str>,
    },
    EnableUnsafe {
        source_span: source_text::SourceSpan,
        atom: language_core::core_vocabulary::UnsafeAtom,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoweredExclusionVocabulary {
    CrashCause,
    PhysicalAuthorityClass,
}

/// Authenticated Build author, sealed before source custody ends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweredNativeAuthor {
    pub author_package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub root_scope: bool,
    pub declaration_path: Box<str>,
    pub callable_identity: Box<str>,
    pub source_occurrence_digest: [u8; 32],
    pub resolution_stratum: source_admission::SourceResolutionStratum,
}

/// A named Build operand retains each authored component and the application
/// at the component where it was written. It has no syntax-table handles.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweredBuildOperand {
    pub path: std::sync::Arc<[(Box<str>, source_text::SourceSpan)]>,
    pub application: Option<std::sync::Arc<LoweredBuildApplication>>,
    pub structural_type: Option<std::sync::Arc<LoweredBuildType>>,
    pub const_unsigned: Option<(u64, source_text::SourceSpan)>,
    pub const_unsigned_type: Option<Box<str>>,
}

/// Structural type operand retained for closed Build declaration selections.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoweredBuildType {
    Unit,
    Named(Box<str>, source_text::SourceSpan),
    Generic {
        name: (Box<str>, source_text::SourceSpan),
        lifetimes: std::sync::Arc<[(Box<str>, source_text::SourceSpan)]>,
        arguments: std::sync::Arc<[LoweredBuildType]>,
    },
    Reference {
        referee: std::sync::Arc<LoweredBuildType>,
        access: language_core::ReferenceAccess,
        lifetime: Option<(Box<str>, source_text::SourceSpan)>,
    },
    Array {
        element: std::sync::Arc<LoweredBuildType>,
        length: usize,
    },
    Slice(std::sync::Arc<LoweredBuildType>),
    Constrained {
        base: std::sync::Arc<LoweredBuildType>,
        constraints: std::sync::Arc<[LoweredBuildConstraint]>,
    },
    ConstUnsigned(u64),
    ConstBool(bool),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweredBuildConstraint {
    pub name: (Box<str>, source_text::SourceSpan),
    pub arguments: std::sync::Arc<[LoweredBuildType]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweredBuildApplication {
    pub lifetimes: std::sync::Arc<[(Box<str>, source_text::SourceSpan)]>,
    pub arguments: std::sync::Arc<[LoweredBuildOperand]>,
    pub member: Option<LoweredBuildOperand>,
}

/// Authenticated core locator application, before erasing source types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoweredNativeLocator {
    ForeignBinding([u64; 3]),
    ForeignExport([u64; 3]),
    FunctionFieldBinding,
}

/// Exact lowered boundary operation site paired with its Build selection payload.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoweredBuildSelectionCall {
    pub machine: MachineId,
    pub operation: semantic_vocabulary::OperationId,
    pub selection: LoweredBuildSelection,
}

/// The formal observations shared by the applications in one authored signature.
#[derive(Debug, Clone)]
pub struct ClauseApplications {
    pub diagnostic: MachineId,
    pub inputs: Vec<terminal_psi::ValueDeclaration>,
    pub places: Vec<terminal_psi::StructuralParameterDeclaration>,
    pub result: terminal_psi::TerminalMachineResult,
    pub calls: Vec<ClauseCall>,
}

/// One selected call's substituted requirement, with only the conditions
/// available at that expression before the call forms its result.
#[derive(Debug, Clone)]
pub struct ClauseCall {
    pub premises: Vec<semantic_vocabulary::Proposition>,
    pub requirement: semantic_vocabulary::Proposition,
    pub at_completion: bool,
    pub source: Option<source_text::SourceSpan>,
}

/// The complete declared identity of the source implementation operand and
/// the exact declaration that supplied it. This is source-preparation metadata,
/// not a runtime conformance record or permission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedSourceOperand {
    pub identity: Box<str>,
    pub supplier: SymbolHandle,
    pub static_record: Option<SelectedStaticRecordOperand>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedStaticRecordOperand {
    pub parameter: SymbolHandle,
    pub application: Box<str>,
    /// The checked signature when the call applies the method's own arguments.
    pub method_application: Option<SymbolHandle>,
}

/// The source of a retained predicate, ordered by its module declaration identity.
#[derive(Debug, Clone)]
pub struct PredicateSource {
    pub declaration: terminal_psi::TerminalIdentityIndex,
    pub name: Box<str>,
    pub machine: MachineId,
    pub source_span: Option<source_text::SourceSpan>,
}

/// One call through an implementation parameter in a machine stage 04
/// generated for a static application: which machine holds the call, the
/// parameter and the requirement it was written against, and the member the
/// application selected for it. All identities; nothing here is a spelling.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Selected {
    pub caller: MachineId,
    /// The exact public header used by this invocation. Synthetic checking
    /// models without a source call leave this absent.
    pub required_contract: Option<semantic_vocabulary::ContractId>,
    /// The complete operand and its actual supplying declaration before source
    /// closes. Synthetic checking models have no source operand.
    pub source_operand: Option<SelectedSourceOperand>,
    pub parameter: SymbolHandle,
    pub declaring_trait: SymbolHandle,
    pub requirement: SymbolHandle,
    pub implementation: MachineId,
    /// The literals the call binds the requirement's value parameters to
    /// (`Selected::apply::<7>(x)`), in declaration order, read from the
    /// call's own static arguments; empty when it has none.
    pub value_arguments: Vec<semantic_vocabulary::ScalarTerm>,
}

/// Implementation row binding a machine to a trait requirement (conformances.md,
/// "Binding a machine to a requirement": the machine "refines the complete
/// requirement: parameters, results, preconditions, guarantees", and "A
/// matching signature is insufficient."). Checked even if unselected.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConformanceWitness {
    pub declaring_trait: SymbolHandle,
    pub requirement: SymbolHandle,
    pub implementation: SymbolHandle,
    /// Exact applied values; empty for a universally checked declaration.
    pub value_arguments: Vec<semantic_vocabulary::ScalarTerm>,
}

/// Symbolic root of a data invariant, substituted before observing storage.
pub fn self_place() -> Option<semantic_vocabulary::PlaceId> {
    semantic_vocabulary::PlaceId::new(1)
}

impl Elaboration {
    /// An implicit machine may anchor diagnostics without being an executable
    /// root. Its service requirements still belong to the machine itself.
    pub fn clear_program_entry(&mut self) {
        self.module.entry = None;
        self.module.interfaces.root_service_reach = Default::default();
    }

    /// The callee binder whose requirement row is `callee` and the caller
    /// binder whose requirement row is `caller`, when they differ: a clause
    /// over the callee's binder reads as the same clause over the caller's.
    pub fn binder_renaming(
        &self,
        callee: MachineId,
        caller: MachineId,
    ) -> Option<((u32, u32), (u32, u32))> {
        if callee == caller || self.static_schemas.is_empty() {
            return None;
        }
        let binder = |machine: MachineId| {
            self.static_schemas
                .iter()
                .flat_map(|schema| &schema.bindings)
                .find(|binding| {
                    binding.members.iter().any(|member| {
                        member
                            .instances
                            .iter()
                            .any(|instance| instance.machine == machine)
                    })
                })
                .map(|binding| binding.parameter)
        };
        let (callee, caller) = (binder(callee)?, binder(caller)?);
        (callee != caller).then(|| {
            (
                (callee.arena_index(), callee.generation()),
                (caller.arena_index(), caller.generation()),
            )
        })
    }

    /// Each generic call that forwards one of the caller's own record binders
    /// to a callee binder: `(caller, site, callee binder, caller binder)`.
    /// The callee's clauses state over the forwarded binder what they state
    /// over its own.
    pub fn forwarded_binders(
        &self,
    ) -> Vec<(
        MachineId,
        semantic_vocabulary::InvocationSite,
        (u32, u32),
        (u32, u32),
    )> {
        if self.static_reach_applications.is_empty()
            || self.static_conformances.is_empty()
            || self.static_schemas.is_empty()
        {
            return Vec::new();
        }
        let mut rows = Vec::new();
        for application in &self.static_reach_applications {
            for argument in &application.arguments {
                let Some(question) = self.static_conformances.get(argument.conformance as usize)
                else {
                    continue;
                };
                let crate::contracts::StaticImplementation::Parameter(parameter) =
                    question.implementation
                else {
                    continue;
                };
                if let Some((from, to)) =
                    self.binder_renaming(argument.requirement, parameter.requirement)
                {
                    let row = (application.caller, application.site, from, to);
                    if !rows.contains(&row) {
                        rows.push(row);
                    }
                }
            }
        }
        rows
    }

    /// Use a service's source name in diagnostics when it identifies one
    /// application. Distinct applications of the same trait keep their
    /// portable identities so an error can distinguish them.
    pub fn service_display_name(&self, service: semantic_vocabulary::ServiceId) -> Option<&str> {
        let services = &self.module.interfaces.services;
        let position = services.iter().position(|row| row.id == service)?;
        let names = &self.reach.names;
        if let Some(name) = names.get(position)
            && !name.is_empty()
            && !names
                .iter()
                .enumerate()
                .any(|(other, candidate)| other != position && candidate == name)
        {
            return Some(name);
        }
        self.module.identities.text(services[position].identity)
    }

    /// Diagnostic display name for a boundary callable, falling back to its
    /// canonical module identity when no file-qualified display name was recorded.
    pub fn boundary_display_name(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<&str> {
        if let Ok(position) = self
            .boundary_display_names
            .binary_search_by_key(&boundary, |(id, _)| *id)
        {
            return Some(self.boundary_display_names[position].1.as_ref());
        }
        self.module
            .boundary_machine(boundary)
            .and_then(|declaration| self.module.identities.text(declaration.identity))
    }

    /// Total lowered operations across all machines in this elaboration.
    pub fn lowered_instruction_count(&self) -> u64 {
        if !self.sources.is_empty() {
            self.sources
                .values()
                .map(|machine| machine.operations.len() as u64)
                .sum()
        } else {
            self.module.operation_count()
        }
    }

    /// Total checking obligations recorded across all machines in this elaboration.
    pub fn obligation_count(&self) -> u64 {
        self.tables
            .machines
            .values()
            .map(|machine| machine.obligations.len() as u64)
            .sum()
    }

    /// Every machine control can pass to from `roots` through the module's
    /// calls, the roots included, sorted. `None` when that set cannot be
    /// read from the calls, so the caller must take every machine.
    ///
    /// The calls followed are the ones the reach judgment charges a caller
    /// for (`ceilings`): each invocation row that names a machine, and each
    /// tail call of a call formation. A machine may also be arrived at with
    /// no call naming it: through a selector value or a dispatch table, as a
    /// callback, an installed interrupt
    /// or a task activation. A module that holds any of those gives no
    /// answer, and neither does a root or callee with no rows here.
    pub fn call_closure(
        &self,
        roots: impl IntoIterator<Item = MachineId>,
    ) -> Option<Vec<MachineId>> {
        use crate::edges::Callee;
        use semantic_vocabulary::TargetMachineCallable;
        let module = &self.module;
        // Indirect dispatch, callbacks, interrupts, and task activations can
        // enter machines that no direct call edge names, so we fail closed to
        // `None` and force callers to inspect the full module.
        if !module.interfaces.callback_applications.is_empty()
            || !module
                .interfaces
                .installed_interrupt_registrations
                .is_empty()
            || !module.execution.task_activation_demands.is_empty()
        {
            return None;
        }
        let mut roots = roots.into_iter();
        let Some(first_root) = roots.next() else {
            return Some(Vec::new());
        };
        let mut visited = self.tables.machines.map(|_, _| false);
        let mut reached = Vec::new();
        let mut pending = Vec::new();
        for root in std::iter::once(first_root).chain(roots) {
            let slot = visited.get_mut(root)?;
            if !*slot {
                *slot = true;
                reached.push(root);
                pending.push(root);
            }
        }
        while let Some(caller) = pending.pop() {
            let machine = module.machine(caller)?;
            let invocations = &self.tables.machines.get(caller)?.invocations;
            for call in invocations.values() {
                match call.callee {
                    Callee::Declared(TargetMachineCallable::Machine(callee)) => {
                        let slot = visited.get_mut(callee)?;
                        if !*slot {
                            *slot = true;
                            reached.push(callee);
                            pending.push(callee);
                        }
                    }
                    Callee::Declared(TargetMachineCallable::Boundary(_)) => {}
                    Callee::Selected { .. } => return None,
                }
            }
            for formation in &machine.call_formations {
                if let Some(callee) = formation.tail_callee {
                    let slot = visited.get_mut(callee)?;
                    if !*slot {
                        *slot = true;
                        reached.push(callee);
                        pending.push(callee);
                    }
                }
            }
        }
        if reached.len() > 1 {
            reached.sort_unstable();
        }
        Some(reached)
    }

    /// The unreachable statements this program's authored machines hold,
    /// each with its machine, in machine order.
    ///
    /// A machine whose declaration says it was generated to close a static
    /// application is left out: what is unreachable there may be so only
    /// for that application's arguments (state_contracts.md:
    /// "Unreachability arises only through generic specialization or
    /// compile-time selection: accepted; no warning solely for that
    /// specialization"). A generic machine whose statements are unreachable
    /// as written says so in its own check form, where its parameters are
    /// rigid and a requirement is called through its interface contract.
    pub fn unreachable_statements(&self) -> impl Iterator<Item = (MachineId, Unreachable)> + '_ {
        authored_machine_sources(&self.module, &self.sources).flat_map(|(machine, sources)| {
            sources.unreachable.iter().map(move |row| (machine, *row))
        })
    }

    /// The authored transition arms of this program's authored machines,
    /// each with its machine, in machine order. Generated machines are left
    /// out for the reason `unreachable_statements` gives: "Do not warn
    /// merely because ordinary generic specialization or compile-time
    /// selection removes an alternative; a generic branch that already
    /// contradicts its own contract is not exempt" (state_contracts.md,
    /// "Unreachable branches"), and the generic machine's own check form is
    /// where it is judged as written.
    pub fn authored_branches(&self) -> impl Iterator<Item = (MachineId, &[Branch])> + '_ {
        authored_machine_sources(&self.module, &self.sources)
            .filter(|(_, sources)| !sources.branches.is_empty())
            .map(|(machine, sources)| (machine, sources.branches.as_slice()))
    }

    /// The `_` arms of this program's authored machines that no declared
    /// case reaches, each with its machine, in machine order. Generated
    /// machines are left out for the reason `authored_branches` gives.
    pub fn dead_wildcards(&self) -> impl Iterator<Item = (MachineId, SourceOrigin)> + '_ {
        authored_machine_sources(&self.module, &self.sources).flat_map(|(machine, sources)| {
            sources
                .dead_wildcards
                .iter()
                .map(move |arm| (machine, *arm))
        })
    }

    pub fn compact_storage(&mut self) {
        self.pack_for_checking();
        self.module.pack_machine_columns();
    }

    /// Consolidates lowered checking tables, source maps, and diagnostic name
    /// slabs onto clean coordinator pages before Stage 06 checking begins so
    /// Stage 05 worker allocator pages can be returned to the OS immediately.
    pub fn pack_for_checking(&mut self) {
        self.tables.pack_for_checking();
        pack_sources_for_checking(&mut self.sources);
        pack_names_for_checking(&mut self.names);
    }

    /// Temporarily exposes prepared provider candidates and isolated witness
    /// boundary conformances on `self.module` before `static_contracts::publish`
    /// finalizes the canonical candidate table, then restores the original
    /// module tables before returning.
    pub fn with_provisional_provider_candidates<T>(
        &mut self,
        action: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let saved_closed_conformances = self.module.proofs.closed_conformance_applications.len();
        if !self.witness_boundary_conformances.is_empty() {
            self.module
                .proofs
                .closed_conformance_applications
                .extend(self.witness_boundary_conformances.iter().cloned());
        }
        let populated_provisional = self.module.interfaces.provider_candidates.is_empty();
        if populated_provisional {
            if !self.provider_candidate_intents.is_empty() {
                self.module
                    .interfaces
                    .provider_candidates
                    .extend(self.provider_candidate_intents.iter().cloned());
            }
            for question in &self.static_conformances {
                let Some(source) = &question.provider else {
                    continue;
                };
                let crate::contracts::StaticImplementation::Machine(candidate) =
                    question.implementation
                else {
                    continue;
                };
                let Some(boundary) = self.module.boundary_machine(source.boundary) else {
                    continue;
                };
                let requirement = boundary.identity;
                let source_requirement = self
                    .module
                    .identities
                    .index_of(&source.source_requirement)
                    .unwrap_or(requirement);
                let callable = self
                    .module
                    .machine(candidate)
                    .and_then(|machine| machine.declaration.as_ref())
                    .map_or(terminal_psi::TerminalIdentityIndex::ABSENT, |decl| {
                        decl.callable
                    });
                let provider_identity = self
                    .module
                    .identities
                    .index_of(&source.provider_identity)
                    .unwrap_or(terminal_psi::TerminalIdentityIndex::ABSENT);
                self.module.interfaces.provider_candidates.push(
                    terminal_psi::ProviderCandidateConformance {
                        boundary: source.boundary,
                        requirement_identity: requirement,
                        source_requirement_identity: source_requirement,
                        declaration_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                        receiving_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                        receiving_region_arguments: Vec::new(),
                        provider_identity,
                        provider_declaration: source.declaration.clone(),
                        candidate_identity: callable,
                        source_candidate_identity: callable,
                        source_candidate_package_identity: None,
                        candidate,
                        signature: terminal_psi::ProviderSignature::empty(),
                        refinement: terminal_psi::ProviderRefinement::empty(),
                    },
                );
            }
        }
        // Final publication excludes ambiguous native/Omega bindings from closed
        // provider proofs. Preserve the same refusal while the native candidate
        // has only a checked-source intent and its published table is still empty.
        let mut masked_identities = Vec::new();
        if !self.external_provider_candidates.is_empty() {
            for native in &self.external_provider_candidates {
                for (index, candidate) in self
                    .module
                    .interfaces
                    .provider_candidates
                    .iter_mut()
                    .enumerate()
                {
                    if candidate.boundary == native.requirement
                        && candidate.provider_identity
                            != terminal_psi::TerminalIdentityIndex::ABSENT
                    {
                        if !populated_provisional {
                            masked_identities.push((index, candidate.provider_identity));
                        }
                        candidate.provider_identity = terminal_psi::TerminalIdentityIndex::ABSENT;
                    }
                }
            }
        }
        let result = action(self);
        if populated_provisional {
            self.module.interfaces.provider_candidates.clear();
        } else {
            for (index, provider_identity) in masked_identities {
                if let Some(candidate) = self.module.interfaces.provider_candidates.get_mut(index) {
                    candidate.provider_identity = provider_identity;
                }
            }
        }
        if self.module.proofs.closed_conformance_applications.len() > saved_closed_conformances {
            self.module
                .proofs
                .closed_conformance_applications
                .truncate(saved_closed_conformances);
        }
        result
    }
}

/// Borrows authored source groups without searching every declaration for every
/// source row. A specialization is excluded only when a declaration says it is
/// generated; source rows without such a declaration retain their diagnostics.
/// Separate field borrows let a checker mutate its tables while retaining these
/// immutable source slices.
pub fn authored_machine_sources<'sources>(
    module: &TerminalModule,
    sources: &'sources crate::CheckingRows<MachineId, MachineSources>,
) -> impl Iterator<Item = (MachineId, &'sources MachineSources)> + 'sources {
    let mut generated = sources.map(|_, _| false);
    if !sources.is_empty() {
        for declared in &module.machines {
            if declared
                .declaration
                .as_ref()
                .is_some_and(|declaration| declaration.specialization.is_some())
                && let Some(generated) = generated.get_mut(declared.id)
            {
                *generated = true;
            }
        }
    }
    sources
        .iter()
        .filter(move |(machine, _)| generated.get(*machine) == Some(&false))
}

fn pack_sources_for_checking(sources: &mut crate::CheckingRows<MachineId, MachineSources>) {
    const PARALLEL_WAVE: usize = 256;
    if sources.is_empty() {
        return;
    }
    let empty_sources = std::sync::Arc::new(IdTable::default());
    let mut shared_sources = arena::FlatFnvMap::default();
    sources.rehome_preserving_sharing(&empty_sources, &mut shared_sources);
    drop(shared_sources);
    if let Some(unique) = sources.get_mut_if_unique() {
        let slice = unique.values_mut();
        if slice.len() > PARALLEL_WAVE && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            slice
                .par_chunks_mut(PARALLEL_WAVE)
                .for_each(MachineSources::pack_wave);
        } else {
            for wave in slice.chunks_mut(PARALLEL_WAVE) {
                MachineSources::pack_wave(wave);
            }
        }
    }
}

fn pack_names_for_checking(names: &mut crate::CheckingRows<MachineId, MachineNames>) {
    const PARALLEL_WAVE: usize = 256;
    if names.is_empty() {
        return;
    }
    let empty_names = std::sync::Arc::new(IdTable::default());
    let mut shared_names = arena::FlatFnvMap::default();
    names.rehome_preserving_sharing(&empty_names, &mut shared_names);
    drop(shared_names);
    if let Some(unique) = names.get_mut_if_unique() {
        let slice = unique.values_mut();
        if slice.len() > PARALLEL_WAVE && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            slice
                .par_chunks_mut(PARALLEL_WAVE)
                .for_each(MachineNames::pack_wave);
        } else {
            for wave in slice.chunks_mut(PARALLEL_WAVE) {
                MachineNames::pack_wave(wave);
            }
        }
    }
}

#[cfg(test)]
mod sf2_3_program_tests {
    use super::*;

    #[test]
    fn pack_for_checking_parallel_sources_and_names_match_single_worker() {
        let mut baseline_sources = crate::CheckingRows::<MachineId, MachineSources>::default();
        let mut baseline_names = crate::CheckingRows::<MachineId, MachineNames>::default();
        for index in 0..600u64 {
            let mut sources = MachineSources::default();
            let span = source_text::SourceSpan {
                source_id: source_text::SourceId(1),
                span: source_text::Span {
                    start: index as usize * 10,
                    end: index as usize * 10 + 5,
                },
            };
            sources.blocks.push(SourceOrigin::Authored(span));
            sources
                .operations
                .push(SourceOrigin::Unpositioned(Unpositioned::MachineEntry));
            baseline_sources.push(sources);

            let mut names = MachineNames {
                machine: Box::from(format!("machine_{index}")),
                state: Box::from("entry"),
                ..Default::default()
            };
            let binder = names.intern_local_binder("local");
            names.push_binding(span, binder);
            baseline_names.push(names);
        }
        let mut parallel_sources = baseline_sources.clone();
        let mut parallel_names = baseline_names.clone();

        worker_budget::ExecutionBudget::with_workers(1)
            .expect("single worker budget")
            .run(|| {
                pack_sources_for_checking(&mut baseline_sources);
                pack_names_for_checking(&mut baseline_names);
            });
        worker_budget::ExecutionBudget::with_workers(16)
            .expect("sixteen worker budget")
            .run(|| {
                pack_sources_for_checking(&mut parallel_sources);
                pack_names_for_checking(&mut parallel_names);
            });

        assert_eq!(baseline_sources.len(), 600);
        assert_eq!(parallel_sources.len(), 600);
        for (left, right) in baseline_sources.iter().zip(parallel_sources.iter()) {
            assert_eq!(left.0, right.0);
            assert!(left.1.is_packed());
            assert!(right.1.is_packed());
            assert!(left.1.blocks.iter().eq(right.1.blocks.iter()));
            assert!(left.1.operations.iter().eq(right.1.operations.iter()));
        }
        for (left, right) in baseline_names.iter().zip(parallel_names.iter()) {
            assert_eq!(left.0, right.0);
            assert_eq!(left.1, right.1);
        }
    }
}
