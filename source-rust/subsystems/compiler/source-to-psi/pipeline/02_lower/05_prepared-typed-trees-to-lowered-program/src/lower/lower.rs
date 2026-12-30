// Lowers one closed machine body (or a folded tail-recursive call component) into
// a Terminal Psi `TerminalMachine`, its `MachineTables`, and `MachineSources`.
//
// We mint every identity (`ValueId`, `EdgeId`, `ObligationId`, `InvocationId`,
// and root `PlaceId`) by pushing its row, so the same integer addresses the
// construct in both the module and `MachineTables`, and each block, operation,
// edge, and obligation gets a `MachineSources` row in lockstep. Records, their
// places, and the lowering-only write log live in `places`.
//
// Evaluation order follows `wiki/spec/language/expressions.md` ("Evaluation
// schedule"): strict operands left then right, call arguments left to right,
// `&&`/`||` evaluate the right operand only when the left does not decide, and
// only the selected transition arm runs. Because each operation is emitted after
// its operands, block order is evaluation order.
//
// Obligations we create (each anchored at the program point immediately before
// the construct it guards — after the preceding operation, or block entry):
// - `OperationSafety` for each partial operation (for `Exact` integers: add,
//   subtract, multiply, divide, remainder, and shift).
// - `CallRequirement` per callee `requires` clause per call (`fact_validity.md`).
// - `NormalGuarantee` per `ensures` clause per normal exit (`control_flow.md`).
// - `ArrivalInvariant` per edge passing scalar or structural arguments to a block
//   or targeting a block with an invariant (such as loop heads and joins).
// - `CrashCoverage` per crash site and cause (`calls_and_outcomes.md`), on both
//   no-successor `Crash`/`InvokeNoNormal` terminators and returning calls that
//   publish crash routes.
//
// A `Crash` terminator carries its cause and `site_guard` (the exact incoming
// conjunction of `branch_value == bool` path decisions). A call with no normal
// completion lowers to `InvokeNoNormal` (or `ExternalCompletion` for external
// boundaries) with `Destination::NoNormal`, publishing no fictional result or
// normal-return guarantee.

// Scope boundary: `lower` creates obligations and emits canonical Terminal Psi
// operations, but never discharges obligations and never runs post-lowering
// ownership/cleanup convergence (that belongs to `elaboration::storage`).
// Lowering takes `&Qualifications` read-only so machines can lower in parallel;
// `apply_machine_qualifications` merges per-machine coercions and structural
// changes back into the shared catalog afterwards in deterministic machine order.

// Directory map (mirrors `source/.../05_prepared-typed-trees-to-lowered-program/lower/`):
// - `boundaries_and_suspension/`: boundary calls (`boundaries`), package uses (`packages`),
//   and suspension lowering (`suspension`).
// - `control/`: control-flow and assembly-graph lowering.
// - `frame_types_and_join_reads/`: content equations (`content_equations`), erased fields
//   (`erased_fields`), index slots (`index_slots`), and join reads (`join_reads`).
// - `machine_order_and_ranking/`: machine order (`machine_order`) and termination ranking
//   (`ranking`).
// - `places/` + `places.rs`: structural places, paths, contents, declarations, and writes.
// - root: `lower.rs` (entry point), `calls.rs`, `operations.rs`, and `operational.rs`.

// Propagate a non-returning path without treating it as an error.
macro_rules! continuing {
    ($evaluation:expr) => {
        match $evaluation? {
            $crate::lower::Reached::Value(value) => value,
            $crate::lower::Reached::Ended(call) => {
                return Ok($crate::lower::Reached::Ended(call));
            }
        }
    };
}

mod boundaries_and_suspension;
mod calls;
pub(crate) use calls::{WriteFrameDirty, publish_write_frames};
#[path = "control/control.rs"]
mod control;
mod frame_types_and_join_reads;
mod machine_order_and_ranking;
pub(crate) mod operational;
mod operations;
pub(crate) mod places;

use boundaries_and_suspension::packages;
pub(crate) use boundaries_and_suspension::suspension;
pub(crate) use frame_types_and_join_reads::index_slots;
use frame_types_and_join_reads::{erased_fields, join_reads};
pub(crate) use machine_order_and_ranking::machine_order;

use arena::IdTable;
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, MachineId, ObligationId, OperationId, PlaceId, Proposition,
    ScalarQualificationSetId, ScalarType, StructuralPlaceKind, StructuralTypeId, ValueId,
};
use terminal_check_tables::obligations::{ObligationKind, ObligationRow};
use terminal_check_tables::values::{RigidType, ValueOrigin, ValueRow};
use terminal_check_tables::{
    Checked, Construct, MachineTables, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::{
    Block, BoundaryParameterKind, ContractClause, MachineContract, Operation,
    RegisterTargetApplicability, ScalarBlockInvariant, StructuralAccess, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralResultDeclaration,
    SuccessorEdge, TerminalMachine, TerminalMachineResult, Terminator, ValueDeclaration,
};

use self::erased_fields::ErasedFieldIndexTable;
use self::index_slots::{IndexSlots, Probe};
use self::places::{Bound, Records, Witness};
use crate::body::outcome::Outcome;
use crate::body::{Body, Signature, Signatures, Statement, ValueType};
use crate::canonical;
use crate::{MachineSources, SourceOrigin, Unpositioned, Unserved, refuse, reject};

#[derive(Debug, Default)]
pub(crate) struct LoweredOutputs {
    pub designated: Vec<(OperationId, crate::DesignatedOperands)>,
    pub installed_interrupts: Vec<(OperationId, usize)>,
    pub theorem_applications: Vec<terminal_psi::TheoremApplication>,
    pub theorem_citations: Vec<terminal_psi::TheoremCitation>,
    pub static_reach_applications: Vec<terminal_psi::static_reach::StaticReachApplication>,
    /// Block invariants for loop heads with `requires` clauses, in head order.
    pub invariants: Vec<ScalarBlockInvariant>,
    /// Declared qualifications per created value (`None` for synthetic proof values).
    pub value_qualifications: Vec<Option<crate::body::Qualification>>,
    pub coercions: Vec<terminal_psi::ScalarQualificationCoercion>,
    pub structural_changes: Vec<terminal_psi::StructuralQualificationChange>,
    pub control_scalar_uses: Vec<(ScalarType, crate::body::Qualification)>,
    pub prepared_returns: Vec<terminal_psi::ScalarReturnQualification>,
    pub qualifications_preapplied: bool,
}

#[derive(Debug)]
pub(crate) struct Lowered {
    pub machine: TerminalMachine,
    pub packages: terminal_psi::TerminalPackageCatalog,
    pub tables: MachineTables,
    pub sources: MachineSources,
    pub outputs: LoweredOutputs,
}

#[derive(Clone, Copy, Default)]
pub(in crate::lower) struct DemandedPlace {
    pub content: Option<ScalarType>,
    pub case: Option<StructuralTypeId>,
    pub entry_only: bool,
}

impl DemandedPlace {
    /// Records a scalar content demand on this place, returning `false` if a
    /// conflicting scalar type was already recorded. Speculative `entry_only`
    /// demands apply only when the place had no prior content demand; any
    /// non-`entry_only` demand upgrades `entry_only` to `false`.
    pub(in crate::lower) fn record_content(
        &mut self,
        scalar_type: ScalarType,
        requested_entry_only: bool,
    ) -> bool {
        if self.content.is_some_and(|previous| previous != scalar_type) {
            return false;
        }
        let was_empty = self.content.is_none();
        self.content = Some(scalar_type);
        self.entry_only = requested_entry_only && (was_empty || self.entry_only);
        true
    }
}

#[derive(Clone, Copy, Default)]
pub(in crate::lower) struct RankSlice {
    pub start: u32,
    pub len: u32,
}

impl RankSlice {
    pub const EMPTY: Self = Self { start: 0, len: 0 };
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::lower) enum RankTransferTarget {
    Member(MachineId),
    AssemblyBlock(BlockId),
}

#[derive(Clone, Copy)]
pub(in crate::lower) struct RankTransfer {
    pub source: BlockId,
    pub target: RankTransferTarget,
    pub ranks: RankSlice,
}

/// One cycle member lowered as a loop head, with its block and parameters.
struct Head {
    member: MachineId,
    block: BlockId,
    parameters: Vec<ValueId>,
    erased_parameters: Vec<ValueDeclaration>,
    structural_parameters: Vec<StructuralParameterDeclaration>,
    /// Slot bindings for each authored parameter across all lanes.
    bindings: Vec<Option<Bound>>,
}

pub(crate) fn machine_with_read_only_qualifications(
    scratch: &mut places::contents::MachineScratch,
    id: MachineId,
    contract: ContractId,
    bodies: &IdTable<MachineId, Body>,
    component: &[MachineId],
    non_tail_component: &[MachineId],
    separate_entry: bool,
    forwarded_consts: &crate::components::ForwardedConsts,
    frame_types: &crate::components::FoldedFrameTypes,
    signatures: Signatures<'_>,
    outcomes: &IdTable<MachineId, Outcome>,
    records: &Records<'_>,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    structural_type_index: Option<
        &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    >,
    type_tree_has_requires: &[bool],
    default_observations: &crate::lower::places::contents::DefaultObservationTable,
    callables: &crate::callables::CallableNamespace,
    boundaries: &crate::declare::boundaries::BoundaryNamespace,
    requirement: bool,
    realized_guarantees: &[terminal_check_tables::RealizedGuarantee],
    qualifications: &crate::qualifications::Qualifications,
) -> Checked<Lowered> {
    let body = terminal_check_tables::row(bodies, id, id, Construct::Machine)?;
    let signature = signatures.get(id.into(), id)?;
    if signature.borrowed.iter().any(|borrowed| {
        matches!(
            signature.parameters.get(borrowed.position),
            Some(ValueType::Rigid(_))
        )
    }) {
        return Err(refuse(
            id,
            Construct::Machine,
            Unserved::Parameter("abstract borrowed type has no physical header"),
        ));
    }
    let (mut lowering, entry, formals, result) = begin(
        id,
        signature,
        signatures,
        outcomes,
        records,
        callables,
        boundaries,
        &body.slots,
        qualifications,
        structural_types,
        structural_type_index,
        Some(default_observations),
        std::mem::take(&mut scratch.demands),
    )?;
    lowering.tables.realized_guarantees = realized_guarantees.to_vec();
    lowering.frame_types = Some(frame_types);
    lowering.non_tail_component = non_tail_component;
    // Bodyless requirements keep only their signature and drop the entry block.
    if requirement {
        lowering.blocks = IdTable::default();
        lowering.sources.blocks = Default::default();
    } else if component.is_empty() {
        // Acyclic machines still check well-formedness of any authored ranking measure.
        lowering.begin_ranking(id)?;
        lowering.body(id, body)?;
    } else {
        lowering.component(
            id,
            bodies,
            component,
            &formals,
            separate_entry,
            forwarded_consts,
        )?;
    }
    let mut lowered = lowering.finish(
        entry,
        formals,
        result,
        contract,
        structural_types,
        structural_type_index,
        type_tree_has_requires,
        default_observations,
        scratch,
    )?;
    // Trim while these rows are still unique, before loop entries can share them.
    lowered.tables.compact_storage();
    lowered.sources.compact();
    Ok(lowered)
}

/// Shared signature header for named machines and stored callable contracts.
pub(crate) type SignatureHeader = crate::callables::headers::CallableHeader;

/// Builds a callable signature header without lowering a body; `context` is
/// used only for diagnostics.
pub(crate) fn signature_header(
    context: MachineId,
    signature: &Signature,
    signatures: &IdTable<MachineId, Signature>,
    outcomes: &IdTable<MachineId, Outcome>,
    records: &Records<'_>,
    callables: &crate::callables::CallableNamespace,
    boundaries: &crate::declare::boundaries::BoundaryNamespace,
    qualifications: &mut crate::qualifications::Qualifications,
) -> Checked<SignatureHeader> {
    // Standalone callable types have no machine contract; requirements pass
    // their own allocated `ContractId`.
    callable_header(
        context,
        ContractId::new(context.get()).expect("a machine identity is nonzero"),
        signature,
        signatures,
        outcomes,
        records,
        callables,
        boundaries,
        crate::callables::headers::CallableCrashPolicy::Closed,
        qualifications,
    )
}

fn callable_header(
    context: MachineId,
    contract: ContractId,
    signature: &Signature,
    signatures: &IdTable<MachineId, Signature>,
    outcomes: &IdTable<MachineId, Outcome>,
    records: &Records<'_>,
    callables: &crate::callables::CallableNamespace,
    boundaries: &crate::declare::boundaries::BoundaryNamespace,
    crash_policy: crate::callables::headers::CallableCrashPolicy,
    qualifications: &mut crate::qualifications::Qualifications,
) -> Checked<SignatureHeader> {
    // Builds parameters and result without lowering a body or reading a call target.
    let declarations = IdTable::default();
    let (lowering, _, formals, result) = begin(
        context,
        signature,
        Signatures {
            theorems: &[],
            machines: signatures,
            declarations: &declarations,
            declaration_aliases: None,
            binder_crash_relaxations: None,
            boundaries,
        },
        outcomes,
        records,
        callables,
        boundaries,
        &signature.parameters,
        qualifications,
        &[],
        None,
        None,
        Vec::new(),
    )?;
    let routes = match &signature.crashes {
        crate::body::CrashCeiling::DeclaredNone => Vec::new(),
        crate::body::CrashCeiling::Authored(routes) => routes.clone(),
        crate::body::CrashCeiling::Inferred
            if crash_policy == crate::callables::headers::CallableCrashPolicy::Open =>
        {
            Vec::new()
        }
        crate::body::CrashCeiling::Inferred => {
            return Err(
                lowering.internal("a runtime callable header has no published crash ceiling")
            );
        }
    };
    let (mut proof, value_qualifications) =
        lowering.signature_header(contract, formals, result, routes)?;
    qualify_contract_declarations(qualifications, context, &value_qualifications, &mut proof)?;
    Ok(SignatureHeader {
        // Requirements omitting `crashes` keep an open crash policy (`effects.md`).
        crash_policy,
        scalar_parameters: proof.parameters.clone(),
        parameter_order: proof.parameter_order.clone(),
        structural_parameters: proof.structural_parameters.clone(),
        result: proof.result.clone(),
        proof,
    })
}

/// Resolves formal value and place IDs for contract clause calls without a body.
fn begin<'a>(
    id: MachineId,
    signature: &'a Signature,
    signatures: Signatures<'a>,
    outcomes: &'a IdTable<MachineId, Outcome>,
    records: &'a Records<'a>,
    callables: &'a crate::callables::CallableNamespace,
    boundaries: &'a crate::declare::boundaries::BoundaryNamespace,
    slots: &'a [ValueType],
    qualifications: &'a crate::qualifications::Qualifications,
    structural_types: &'a [terminal_psi::StructuralTypeDeclaration],
    structural_type_index: Option<
        &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
    >,
    default_observations: Option<&'a crate::lower::places::contents::DefaultObservationTable>,
    demands: Vec<DemandedPlace>,
) -> Checked<(Lowering<'a>, BlockId, Formals, TerminalMachineResult)> {
    let mut lowering = Lowering::new(
        id,
        signature,
        signatures,
        outcomes,
        records,
        callables,
        boundaries,
        slots,
        qualifications,
    );
    lowering.demanded_places = demands;
    lowering.structural_types = structural_types;
    lowering.structural_type_index = structural_type_index;
    lowering.default_observations = default_observations;
    let entry = lowering.block(SourceOrigin::Unpositioned(Unpositioned::MachineEntry));
    let (formals, result) = lowering.formals()?;
    lowering.machine_structural_parameters = formals.records.clone();
    lowering.enter(entry);
    // Allocate one `PublishedGuarantee` ID per `ensures` clause for normal exits.
    for clause in 0..signature.ensures.len() + signature.content_ensures.len() {
        // Content laws follow ordinary guarantees in the published contract,
        // regardless of the order in which the author wrote them.
        let source = clause
            .checked_sub(signature.ensures.len())
            .and_then(|index| signature.content_ensures.get(index))
            .and_then(|equation| equation.text.source)
            .map_or(
                SourceOrigin::Unpositioned(Unpositioned::MachineEntry),
                SourceOrigin::Authored,
            );
        let clause = lowering.position(clause)?;
        let published = lowering.obligation(
            ObligationKind::PublishedGuarantee { clause },
            ProgramPoint::BlockEntry(entry),
            source,
        );
        lowering.published.push(published);
    }
    Ok((lowering, entry, formals, result))
}

/// Machine parameters split into scalar and structural lanes, plus authored order.
#[derive(Default)]
struct Formals {
    scalars: Vec<ValueDeclaration>,
    records: Vec<StructuralParameterDeclaration>,
    order: Vec<BoundaryParameterKind>,
    /// `[erased]` scalar parameters declared in the contract, omitted from runtime lanes.
    erased: Vec<ValueDeclaration>,
    proofs: Vec<terminal_psi::ErasedProofFormal>,
}

fn contract_header(
    id: ContractId,
    signature: &Signature,
    formals: Formals,
    result: TerminalMachineResult,
    ensures: Vec<ContractClause>,
    outcome: &Outcome,
) -> MachineContract {
    MachineContract {
        selected_application: Default::default(),
        parameters: formals.scalars,
        parameter_order: formals.order,
        structural_parameters: formals.records,
        result,
        result_lifetimes: None,
        declared_service_reach: match &signature.reaches {
            crate::Ceiling::Authored(ceiling) => Some(ceiling.clone()),
            crate::Ceiling::Inferred => None,
        },
        declared_synchronous_entries: match &signature.invokes {
            crate::Ceiling::Authored(ceiling) => Some(ceiling.clone()),
            crate::Ceiling::Inferred => None,
        },
        declared_crash_routes: signature.declared_crash_routes().map(<[_]>::to_vec),
        declared_suspension: signature.operational.suspension,
        declared_blocking: signature.operational.blocking,
        declared_must_suspend: signature.operational.must_suspend,
        declared_must_block: signature.operational.must_block,
        declared_must_crash: signature.operational.must_crash,
        published_may_suspend: outcome.operational[0],
        published_may_block: outcome.operational[1],
        published_service_ceiling: outcome.service_reach.clone(),
        published_synchronous_entries: outcome.synchronous_entries.clone(),
        termination: match signature.termination {
            crate::Termination::Silent => semantic_vocabulary::Termination::NoGuarantee,
            crate::Termination::Promised => semantic_vocabulary::Termination::Terminates,
        },
        crash_routes: outcome.crash_routes.clone(),
        erased_scalar_formals: formals.erased,
        erased_proof_formals: formals.proofs,
        requires: signature.requires.to_vec(),
        ensures,
        ..MachineContract::empty(id)
    }
}

/// Builds a requirement's `MachineContract` using the normal formal setup
/// without a body; omitted effect clauses stay open rather than empty.
impl<'a> Lowering<'a> {
    fn new(
        id: MachineId,
        signature: &'a Signature,
        signatures: Signatures<'a>,
        outcomes: &'a IdTable<MachineId, Outcome>,
        records: &'a Records<'a>,
        callables: &'a crate::callables::CallableNamespace,
        boundaries: &'a crate::declare::boundaries::BoundaryNamespace,
        slot_types: &'a [ValueType],
        qualifications: &'a crate::qualifications::Qualifications,
    ) -> Self {
        Self {
            id,
            signature,
            signatures,
            frame_types: None,
            outcomes,
            records,
            structural_types: &[],
            structural_type_index: None,
            default_observations: None,
            callables,
            boundaries,
            roots: IdTable::default(),
            demanded_places: Vec::new(),
            path: Vec::new(),
            tables: MachineTables::default(),
            pending_collection_contracts: Vec::new(),
            writes: Vec::new(),
            owner_changes: Vec::new(),
            sources: MachineSources::default(),
            outputs: LoweredOutputs::default(),
            packages: Default::default(),
            package_uses: Default::default(),
            call_formations: Vec::new(),
            blocks: IdTable::default(),
            operation_locations: IdTable::default(),
            scalar_constants: terminal_semantics::ScalarConstants::default(),
            current: None,
            point: None,
            slots: vec![None; slot_types.len()],
            erased_applications: Vec::new(),
            place_value_indices: Default::default(),
            selected: Vec::new(),
            observed: Vec::new(),
            statement_temporaries: Vec::new(),
            lexical_homes: Vec::new(),
            scalar_subjects: Vec::new(),
            slot_types: std::borrow::Cow::Borrowed(slot_types),
            slot_homes: &[],
            join_reads: None,
            qualifications,
            published: Vec::new(),
            heads: Vec::new(),
            machine_structural_parameters: Vec::new(),
            borrowed_roots: Vec::new(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            assembly_hardware_entry: None,
            owns_body: true,
            fallthrough: None,
            rank_values: Vec::new(),
            block_ranks: IdTable::default(),
            active_rank: None,
            member_rank_bounds: RankSlice::EMPTY,
            rank_transfers: Vec::new(),
            non_tail_component: &[],
        }
    }
}

impl Lowering<'_> {
    /// Allocates scalar, structural, and erased parameter bindings for a
    fn bind_erased_formals(
        &mut self,
        signature: &Signature,
        block: Option<BlockId>,
        formal_values: &[Option<ValueId>],
        formals: &mut Formals,
    ) -> Checked<()> {
        let positions = crate::body::formal_positions(
            &signature.parameters,
            &signature.erased,
            &signature.borrowed,
        );
        for (position, checked) in positions
            .enumerate()
            .filter(|(position, _)| signature.is_erased(*position))
        {
            let value_type = signature.parameters[position];
            let reference = signature.borrowed(position);
            if let ValueType::Record(record, _, _) = value_type
                && reference.is_none()
            {
                if block.is_some() {
                    return Err(refuse(
                        self.id,
                        Construct::Machine,
                        Unserved::Parameter("erased aggregate loop parameter"),
                    ));
                }
                let declaration = self
                    .structural_types
                    .get((record.get() - 1) as usize)
                    .filter(|row| row.id == record)
                    .ok_or_else(|| {
                        self.internal("erased parameter has no structural declaration")
                    })?;
                let proof = self.position(formals.proofs.len())?;
                formals.proofs.push(terminal_psi::ErasedProofFormal {
                    source: terminal_psi::ProofFormalSource::ValueParameter(
                        self.position(position)?,
                    ),
                    type_identity: declaration.identity,
                });
                *self.slot_mut(position)? = Some(Bound::ErasedFormal(proof));
                continue;
            }
            let types = reference
                .into_iter()
                .flat_map(|reference| {
                    reference
                        .proof_fields
                        .iter()
                        .map(|(_, value_type)| *value_type)
                })
                .chain(value_type.scalar().filter(|_| reference.is_none()));
            let mut first = None;
            for (scalar, checked_position) in types.zip(checked) {
                let origin = match block {
                    Some(block) => ValueOrigin::BlockParameter {
                        block,
                        position: self.position(formals.scalars.len() + formals.erased.len())?,
                    },
                    None => ValueOrigin::MachineParameter {
                        position: self.position(checked_position)?,
                    },
                };
                let value = self.value(scalar, origin);
                first.get_or_insert((value, scalar));
                formals.erased.push(declaration(value, scalar));
            }
            let Some((value, scalar)) = first else {
                return Err(refuse(
                    self.id,
                    Construct::Machine,
                    Unserved::Parameter("erased parameter without scalar observations"),
                ));
            };
            if block.is_none() && formal_values[position] != Some(value) {
                return Err(self.internal("erased formals do not follow the result"));
            }
            let bound = if value_type.scalar().is_some() {
                self.qualify(value, value_type.qualification())?;
                Bound::Erased(Witness::Value(value, scalar))
            } else {
                Bound::ErasedRecord(value)
            };
            *self.slot_mut(position)? = Some(bound);
        }
        Ok(())
    }

    /// machine entry (`block = None`) or loop head (`block = Some(...)`).
    fn parameter_formals(
        &mut self,
        signature: &Signature,
        block: Option<BlockId>,
    ) -> Checked<Formals> {
        let mut formals = Formals::default();
        let formal_values = signature.formal_values();
        let positions = crate::body::formal_positions(
            &signature.parameters,
            &signature.erased,
            &signature.borrowed,
        );
        for ((position, value_type), checked) in
            signature.parameters.iter().enumerate().zip(positions)
        {
            if signature.is_erased(position) {
                continue;
            }
            // Borrowed parameters become root places with the reference's
            // access (scalar referents use a primitive storage home).
            if let Some(borrowed) = signature.borrowed(position) {
                let (referent, scalar) = match *value_type {
                    ValueType::Record(record, _, _) => (record, false),
                    ValueType::Scalar(..) => (
                        self.records
                            .primitive(*value_type, borrowed.home.as_deref(), self.id)?,
                        true,
                    ),
                    ValueType::Rigid(_) => {
                        return Err(self.internal("a borrowed formal of a rigid type"));
                    }
                };
                let lane = self.position(formals.records.len())?;
                let kind =
                    block.map_or(StructuralPlaceKind::Parameter { position: lane }, |block| {
                        StructuralPlaceKind::BlockParameter {
                            block,
                            position: lane,
                        }
                    });
                let (place, _) = self.root(kind, referent)?;
                if block.is_none() && place.get() != formals.records.len() as u64 + 1 {
                    return Err(self.internal("place formals are not the first places"));
                }
                // Attach referent domains on the parameter place unless a
                // pre-qualified primitive array row already stores them.
                // Policy-qualified fixed-array elements mirror their policy
                // as a structural domain instead of `catalog.primitives`, so
                // borrowed scalar parameters targeting them carry that domain.
                let (qualifications, projected_qualifications) = if scalar
                    && let Some(ValueType::Scalar(scalar_type, known_qual)) =
                        self.records.primitive_value_type(referent)
                    && !known_qual.is_none()
                {
                    let mut domains = Vec::new();
                    if !self
                        .qualifications
                        .catalog
                        .primitives
                        .iter()
                        .any(|row| row.structural_type == referent)
                    {
                        if let Some(policy) = known_qual.policy
                            && let Some(policy_domain) = self
                                .qualifications
                                .policy_structural_domain(referent, scalar_type, policy)
                        {
                            domains.push(policy_domain);
                        }
                        if !known_qual.domains.is_empty() {
                            for domain in self
                                .qualifications
                                .structural(self.id, referent, known_qual)?
                            {
                                if !domains.contains(&domain) {
                                    domains.push(domain);
                                }
                            }
                        }
                        if domains.len() > 1 {
                            domains.sort_unstable();
                        }
                    }
                    (domains, Vec::new())
                } else {
                    self.memberships(referent, value_type.qualification())?
                };
                formals.records.push(StructuralParameterDeclaration {
                    place,
                    position: lane,
                    structural_type: referent,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: places::borrowed_access(borrowed.access),
                    qualifications: qualifications.into(),
                    projected_qualifications: projected_qualifications.into(),
                    additional_input_qualifications: terminal_psi::ThinList::new(),
                });
                formals.order.push(BoundaryParameterKind::Structural);
                self.borrowed_roots
                    .push((place, places::borrowed_access(borrowed.access)));
                *self.slot_mut(position)? = Some(if scalar {
                    Bound::Home(place)
                } else {
                    Bound::Record(place)
                });
                continue;
            }
            match *value_type {
                // Rigid-type parameters act like opaque scalar values with no facts.
                ValueType::Scalar(..) | ValueType::Rigid(_) => {
                    let (scalar_type, rigid) = value_type
                        .declared()
                        .ok_or_else(|| self.internal("a value formal has no declaration"))?;
                    let origin = match block {
                        Some(block) => ValueOrigin::BlockParameter {
                            block,
                            position: self.position(formals.scalars.len())?,
                        },
                        None => ValueOrigin::MachineParameter {
                            position: self.position(checked.start)?,
                        },
                    };
                    let value = self.tables.values.push(ValueRow {
                        scalar_type,
                        origin,
                        rigid,
                    });
                    if let Some(block) = block {
                        self.parameter(block, value, scalar_type)?;
                    }
                    // Clauses reference scalar parameters by the IDs from `body::formal_values`.
                    if block.is_none() && formal_values.get(position) != Some(&Some(value)) {
                        return Err(self.internal("scalar formals are not the first values"));
                    }
                    formals.scalars.push(declaration(value, scalar_type));
                    self.qualify(value, value_type.qualification())?;
                    formals.order.push(BoundaryParameterKind::Scalar);
                    *self.slot_mut(position)? = Some(Bound::Scalar(value));
                }
                // Owned record parameters become root places holding entry content.
                ValueType::Record(record, qualification, _) => {
                    let lane = self.position(formals.records.len())?;
                    let kind =
                        block.map_or(StructuralPlaceKind::Parameter { position: lane }, |block| {
                            StructuralPlaceKind::BlockParameter {
                                block,
                                position: lane,
                            }
                        });
                    let (place, _) = self.root(kind, record)?;
                    // Clauses reference the `k`-th record parameter as place `k + 1`.
                    if block.is_none() && place.get() != formals.records.len() as u64 + 1 {
                        return Err(self.internal("place formals are not the first places"));
                    }
                    let (qualifications, projected_qualifications) =
                        self.memberships(record, qualification)?;
                    formals.records.push(StructuralParameterDeclaration {
                        place,
                        position: lane,
                        structural_type: record,
                        multiplicity: self.records.multiplicity(record, self.id)?,
                        access: StructuralAccess::Owned,
                        qualifications: qualifications.into(),
                        projected_qualifications: projected_qualifications.into(),
                        additional_input_qualifications: terminal_psi::ThinList::new(),
                    });
                    formals.order.push(BoundaryParameterKind::Structural);
                    *self.slot_mut(position)? = Some(Bound::Record(place));
                }
            }
        }
        if let Some(block) = block {
            self.bind_erased_formals(signature, Some(block), &formal_values, &mut formals)?;
            let target = self.blocks.get_mut(block).ok_or_else(|| Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(self.id, Construct::Block(block)),
                source_span: None,
                detail: Box::from("a parameter block is missing"),
                obligation: None,
            })?;
            target.erased_scalar_formals = formals.erased.clone();
            target.structural_parameters = formals.records.clone();
        }
        Ok(formals)
    }

    fn formals(&mut self) -> Checked<(Formals, TerminalMachineResult)> {
        let signature = self.signature;
        let mut formals = self.parameter_formals(signature, None)?;
        let formal_values = signature.formal_values();
        // Scalar results take the value ID right after scalar parameters (for
        // `ensures` clauses); record results allocate a dedicated root place.
        let result = match signature.result {
            None => TerminalMachineResult::Unit,
            Some(value_type @ (ValueType::Scalar(..) | ValueType::Rigid(_))) => {
                let (scalar_type, rigid) = value_type
                    .declared()
                    .ok_or_else(|| self.internal("a value result has no declaration"))?;
                let value = match rigid {
                    None => self.value(scalar_type, ValueOrigin::MachineResult),
                    Some(rigid) => self.rigid_value(rigid, ValueOrigin::MachineResult),
                };
                if value.get() != formals.scalars.len() as u64 + 1 {
                    return Err(self.internal("the result does not follow the scalar formals"));
                }
                self.qualify(value, value_type.qualification())?;
                TerminalMachineResult::Scalar(declaration(value, scalar_type))
            }
            Some(ValueType::Record(record, qualification, _)) => {
                let (place, _) = self.root(StructuralPlaceKind::Result, record)?;
                let (qualifications, projected_qualifications) =
                    self.memberships(record, qualification)?;
                TerminalMachineResult::Structural(StructuralResultDeclaration {
                    place,
                    structural_type: record,
                    multiplicity: self.records.multiplicity(record, self.id)?,
                    qualifications: qualifications.into(),
                    projected_qualifications: projected_qualifications.into(),
                    reference_sources: terminal_psi::ThinList::new(),
                })
            }
        };
        // Erased scalar parameters follow the result ID; they appear only in
        // the contract and occupy no runtime lane (`encoding.md`).
        self.bind_erased_formals(signature, None, &formal_values, &mut formals)?;
        let bindings: Vec<_> = formals
            .records
            .iter()
            .map(|formal| {
                self.exact_root(formal.place)
                    .map(|exact| (formal.place, exact))
            })
            .collect::<Checked<_>>()?;
        // Name fields read by contract/crash clauses even if the body never reads them.
        for clause in signature.observing_clauses() {
            self.name_clause_contents(
                clause,
                &bindings,
                result.structural().map(|result| result.place),
            )?;
        }
        Ok((formals, result))
    }
}

struct Lowering<'a> {
    id: MachineId,
    signature: &'a Signature,
    signatures: Signatures<'a>,
    frame_types: Option<&'a crate::components::FoldedFrameTypes>,
    outcomes: &'a IdTable<MachineId, Outcome>,
    records: &'a Records<'a>,
    structural_types: &'a [terminal_psi::StructuralTypeDeclaration],
    structural_type_index:
        Option<&'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>>,
    default_observations: Option<&'a crate::lower::places::contents::DefaultObservationTable>,
    callables: &'a crate::callables::CallableNamespace,
    boundaries: &'a crate::declare::boundaries::BoundaryNamespace,
    qualifications: &'a crate::qualifications::Qualifications,
    /// Root structural places allocated in this machine, indexed by `PlaceId`.
    roots: IdTable<PlaceId, (StructuralPlaceKind, StructuralTypeId)>,
    /// Scalar leaves and sum tags read by operations or clauses, indexed by `ExactPlaceId`.
    demanded_places: Vec<DemandedPlace>,
    /// Branch facts (`cond == bool`) on the path to `current`, in program
    /// order. Case dispatch choices live in `selected`, not here.
    path: Vec<Proposition>,
    tables: MachineTables,
    pending_collection_contracts: Vec<crate::body::CollectionContract>,
    /// Lowering-only log of storage writes in program order.
    writes: Vec<places::WriteRow>,
    owner_changes: Vec<places::OwnerChange>,
    sources: MachineSources,
    outputs: LoweredOutputs,
    packages: terminal_psi::TerminalPackageCatalog,
    package_uses: packages::PackageUses,
    call_formations: Vec<terminal_psi::CallFormation>,
    blocks: IdTable<BlockId, Draft>,
    /// Block and index of each emitted operation for O(1) lookup.
    operation_locations: IdTable<OperationId, Option<(BlockId, usize)>>,
    scalar_constants: terminal_semantics::ScalarConstants,
    /// Currently open block, or `None` after a terminator.
    current: Option<BlockId>,
    /// Program point after the last emitted operation in `current`.
    point: Option<ProgramPoint>,
    slots: Vec<Option<Bound>>,
    erased_applications: Vec<semantic_vocabulary::ScalarTerm>,
    /// Original erased value-index terms per root for checking reassignments.
    place_value_indices: ErasedFieldIndexTable,
    /// Enclosing case-dispatch arms (outermost first) with their tag and payload bindings.
    selected: Vec<places::Chosen>,
    observed: Vec<places::Observed>,
    /// `OwnedTemporary` roots created during the current statement, retired in
    /// reverse order if the statement does not keep a reference into them.
    statement_temporaries: Vec<PlaceId>,
    /// Named homes that may require executable cleanup in the current arm.
    lexical_homes: Vec<PlaceId>,
    scalar_subjects: Vec<(arena::Handle<crate::body::CompletedValueCapture>, ValueId)>,
    /// Declared `ValueType` for each local slot.
    slot_types: std::borrow::Cow<'a, [ValueType]>,
    slot_homes: &'a [Option<StructuralTypeId>],
    join_reads: Option<join_reads::JoinReads>,
    /// `PublishedGuarantee` ID for each `ensures` clause.
    published: Vec<ObligationId>,
    /// Loop heads for this machine's call cycle (empty if acyclic).
    heads: Vec<Head>,
    /// Machine structural parameters, retained for store restriction queries.
    machine_structural_parameters: Vec<StructuralParameterDeclaration>,
    /// Sorted borrowed parameter roots; borrows beneath them reborrow the
    /// incoming borrow (`Lender::Incoming`) instead of owned storage.
    borrowed_roots: Vec<(PlaceId, StructuralAccess)>,
    /// True only for the machine that authored the current body (controls warnings).
    owns_body: bool,
    assembly_target_requirement: RegisterTargetApplicability,
    assembly_verbatim: bool,
    assembly_hardware_entry: Option<terminal_psi::AssemblyHardwareEntry>,
    /// Empty fallthrough block after a guarded arm, used to record unguarded branches.
    fallthrough: Option<crate::Branch>,
    /// Append-only pool of observed rank tuples indexed by `RankSlice`.
    rank_values: Vec<terminal_psi::TerminalIntegerRankValue>,
    /// Ranking measures captured per block; tail jumps measure successor values separately.
    block_ranks: IdTable<BlockId, Option<RankSlice>>,
    active_rank: Option<RankSlice>,
    member_rank_bounds: RankSlice,
    /// Tail-jump and assembly-block rank transfers referencing `rank_values`.
    rank_transfers: Vec<RankTransfer>,
    /// Non-tail ranked cycle members during compile-time evaluation (empty otherwise).
    non_tail_component: &'a [MachineId],
}

/// Outcome of lowering an expression: a value, or the non-returning site that ended control.
#[derive(Debug)]
pub(super) enum Reached<T> {
    Value(T),
    Ended(SourceOrigin),
}

/// `Reached::Ended` is a normal lowering outcome, not a refusal.
pub(super) type Evaluation<T> = Checked<Reached<T>>;

impl<T> Reached<T> {
    fn map<U>(self, transform: impl FnOnce(T) -> U) -> Reached<U> {
        match self {
            Self::Value(value) => Reached::Value(transform(value)),
            Self::Ended(call) => Reached::Ended(call),
        }
    }
}

#[derive(Default)]
struct Draft {
    assembly_exit: Option<terminal_psi::AssemblyExitConstraint>,
    parameters: Vec<ValueDeclaration>,
    erased_scalar_formals: Vec<ValueDeclaration>,
    structural_parameters: Vec<StructuralParameterDeclaration>,
    operations: Vec<Operation>,
    terminator: Option<Terminator>,
}

enum Value {
    Scalar(ValueId),
    /// Unaliased root place holding a record value.
    Record(PlaceId),
    Unit,
}

fn declaration(id: ValueId, scalar_type: ScalarType) -> ValueDeclaration {
    ValueDeclaration {
        id,
        scalar_type,
        qualifications: ScalarQualificationSetId::ZERO,
    }
}

fn successor(edge: EdgeId, target: BlockId, arguments: Vec<ValueId>) -> SuccessorEdge {
    SuccessorEdge {
        edge,
        target,
        arguments: arguments.into(),
        erased_arguments: terminal_psi::ThinList::new(),
        erased_proof_arguments: terminal_psi::ThinList::new(),
        structural_arguments: terminal_psi::ThinList::new(),
        cleanup_actions: terminal_psi::ThinList::new(),
    }
}

impl<'a> Lowering<'a> {
    /// True if `root` is an owned value of a proved-empty type (borrowed
    /// places, attachments, and result placeholders return false).
    fn empty_owned_value(&self, root: PlaceId) -> bool {
        self.roots.get(root).is_some_and(|(kind, ty)| {
            !matches!(
                kind,
                StructuralPlaceKind::Result | StructuralPlaceKind::ProviderAttachment { .. }
            ) && self.root_loan_access(root).is_none()
                && self.records.inhabitation.status(*ty)
                    == terminal_semantics::inhabitation::Status::ProvedEmpty
        })
    }

    fn root_loan_access(&self, root: PlaceId) -> Option<StructuralAccess> {
        let index = self
            .borrowed_roots
            .binary_search_by_key(&root, |&(place, _)| place)
            .ok()?;
        Some(self.borrowed_roots[index].1)
    }

    pub(in crate::lower) fn push_ranks(
        &mut self,
        values: &[terminal_psi::TerminalIntegerRankValue],
    ) -> RankSlice {
        let start = u32::try_from(self.rank_values.len()).expect("rank pool exceeds u32");
        let len = u32::try_from(values.len()).expect("rank tuple exceeds u32");
        self.rank_values.extend_from_slice(values);
        RankSlice { start, len }
    }

    pub(in crate::lower) fn rank_slice(
        &self,
        slice: RankSlice,
    ) -> &[terminal_psi::TerminalIntegerRankValue] {
        let start = slice.start as usize;
        &self.rank_values[start..start + slice.len as usize]
    }

    fn qualify(
        &mut self,
        value: ValueId,
        qualification: crate::body::Qualification,
    ) -> Checked<()> {
        self.outputs
            .value_qualifications
            .resize(self.tables.values.len(), None);
        let slot = usize::try_from(value.get() - 1)
            .ok()
            .and_then(|index| self.outputs.value_qualifications.get_mut(index))
            .ok_or_else(|| terminal_check_tables::Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(self.id, Construct::Machine),
                source_span: None,
                detail: "a qualification names a value outside this lowering".into(),
                obligation: None,
            })?;
        if slot.is_some_and(|previous| previous != qualification) {
            return Err(self.internal("a qualification change reused its operand's value identity"));
        }
        *slot = Some(qualification);
        Ok(())
    }

    fn qualify_contract(&self, contract: &mut MachineContract) -> Checked<()> {
        for (source, target) in [
            (
                &self.signature.membership_requires,
                &mut contract.membership_requires,
            ),
            (
                &self.signature.membership_ensures,
                &mut contract.membership_ensures,
            ),
            (
                &self.signature.termination_premises,
                &mut contract.termination_premises,
            ),
        ] {
            *target = source
                .iter()
                .map(|membership| self.qualifications.runtime_membership(self.id, membership))
                .collect::<Checked<_>>()?;
            target.sort();
            target.dedup();
        }
        self.qualify_content_equations(contract)?;
        Ok(())
    }

    /// Lowers a body's statements and adds an implicit Unit return if control
    /// falls off the end.
    ///
    /// When a statement ends all paths at a non-returning call
    /// (`state_contracts.md`), lowering stops there and skips later statements
    /// (recording the first unreachable one for diagnostics) because they add
    /// no runtime code, cleanup, or proof checks.
    fn body(&mut self, member: MachineId, body: &Body) -> Checked<()> {
        self.owns_body = member == self.id;
        // Cycle folding can combine multiple source bodies into one Psi machine.
        self.assembly_target_requirement = self
            .assembly_target_requirement
            .intersect(body.assembly_target_requirement)
            .ok_or_else(|| {
                refuse(
                    member,
                    Construct::Machine,
                    Unserved::Machine("transition bodies require incompatible assembly targets"),
                )
            })?;
        self.assembly_verbatim |= body.assembly_verbatim;
        self.fallthrough = None;
        self.slot_homes = self.records.slot_homes(member, self.id)?;
        let entry = self.current()?;
        let source = self
            .sources
            .blocks
            .get(entry)
            .ok_or_else(|| self.internal("a body entry has no source correspondence"))?;
        let source = match source {
            terminal_check_tables::program::SourceOrigin::Authored(span) => {
                SourceOrigin::Authored(span)
            }
            terminal_check_tables::program::SourceOrigin::Unpositioned(reason) => {
                SourceOrigin::Unpositioned(reason)
            }
        };
        // Move by-value parameters that need storage homes before branches can
        // borrow or write them; locals create their homes at initialization.
        for (slot, home) in self.slot_homes.iter().copied().enumerate() {
            if let (Some(home), Some(Bound::Scalar(value))) = (home, *self.slot_mut(slot)?) {
                let qualification = self.slot_type(slot)?.qualification();
                let place = self.establish_home(value, home, qualification, source)?;
                *self.slot_mut(slot)? = Some(Bound::Home(place));
            }
        }
        let (prefix, forwarded) = body.split_forwarded_match();
        let mut statements = body.statements.iter().enumerate();
        while let Some((index, statement)) = statements.next() {
            if let Some(value) = forwarded
                && index == prefix.len()
            {
                self.complete_value(value)?;
                break;
            }
            let lowered = self.statement(statement)?;
            let Reached::Ended(call) = lowered else {
                continue;
            };
            // Skip erased bindings and register declarations when finding unreachable statements.
            let first = statements.find_map(|(_, statement)| match statement {
                Statement::Witness { .. } | Statement::AssemblyRegister { .. } => None,
                Statement::Observe { value, .. }
                | Statement::Bind { value, .. }
                | Statement::Decompose { subject: value }
                | Statement::ProveCase { subject: value, .. }
                | Statement::Evaluate {
                    expression: value, ..
                } => Some(value.source),
                Statement::RegisterAccess { source, .. }
                | Statement::GlobalDescriptorTable { source, .. }
                | Statement::FxState { source, .. }
                | Statement::PrivilegeExit { source, .. }
                | Statement::AssemblyAdjacent { source, .. }
                | Statement::AssemblyGraph { source, .. }
                | Statement::Declare { source, .. }
                | Statement::Store { source, .. }
                | Statement::Dispatch { source, .. }
                | Statement::Arm { source, .. } => Some(*source),
                Statement::CaptureReference { .. } => {
                    Some(SourceOrigin::Unpositioned(Unpositioned::SpanAbsent))
                }
            });
            if self.owns_body
                && let Some(statement) = first
            {
                self.sources.unreachable.push(crate::Unreachable {
                    statement: statement.into(),
                    call: call.into(),
                });
            }
            break;
        }
        if self.open() {
            match self.signature.result {
                None => {
                    self.return_unit(SourceOrigin::Unpositioned(Unpositioned::ImplicitReturn))?
                }
                Some(_) => {
                    // Non-Unit machines cannot fall off the end without returning or diverging.
                    return Err(reject(
                        self.id,
                        SourceOrigin::Unpositioned(Unpositioned::ImplicitReturn),
                        "value machine can fall off its end",
                    ));
                }
            }
        }
        Ok(())
    }

    /// Looks up a cycle member's signature (used by `component`, which lowers
    /// tail-recursive cycles as block backedges with one head block per member,
    /// turning each member's `requires` into a head `ScalarBlockInvariant` per
    /// `control_flow.md` and `state_contracts.md`).
    pub(super) fn member_signature(
        &self,
        member: MachineId,
    ) -> Checked<std::borrow::Cow<'a, Signature>> {
        let signature = self.signatures.get(member.into(), self.id)?;
        Ok(match self.frame_types {
            Some(frame_types) => frame_types.rebind_signature(self.id, member, signature),
            None => std::borrow::Cow::Borrowed(signature),
        })
    }

    fn component(
        &mut self,
        id: MachineId,
        bodies: &'a IdTable<MachineId, Body>,
        component: &[MachineId],
        formals: &Formals,
        separate_entry: bool,
        forwarded_consts: &crate::components::ForwardedConsts,
    ) -> Checked<()> {
        let entered_bindings = self.slots.clone();
        for member in component {
            let signature = self.member_signature(*member)?;
            let block = self.block(SourceOrigin::Unpositioned(Unpositioned::LoopHead));
            self.sources.heads.push((block, *member));
            self.slots = vec![None; signature.parameters.len()];
            let parameters = self.parameter_formals(&signature, Some(block))?;
            let scalars: Vec<_> = parameters.scalars.iter().map(|formal| formal.id).collect();
            let clause_scalars = if parameters.erased.is_empty() {
                scalars.clone()
            } else {
                let mut mapped = scalars.clone();
                if matches!(
                    signature.result,
                    Some(ValueType::Scalar(..) | ValueType::Rigid(_))
                ) {
                    mapped.push(ValueId::new(1).expect("nonzero placeholder value id"));
                }
                mapped.extend(parameters.erased.iter().map(|formal| formal.id));
                mapped
            };
            let roots: Vec<_> = parameters
                .records
                .iter()
                .map(|formal| Some(canonical::FormalStorage::whole(formal.place)))
                .collect();
            if !signature.requires.is_empty() {
                let mut clauses = Vec::with_capacity(signature.requires.len());
                for clause in signature.requires.iter() {
                    clauses.push(canonical::substitute_parameters(
                        clause,
                        &clause_scalars,
                        &roots,
                        &self.tables.values,
                        id,
                    )?);
                }
                self.outputs.invariants.push(ScalarBlockInvariant {
                    machine: id,
                    header: block,
                    predicate: canonical::conjunction(clauses, id)?,
                    arrivals: Vec::new(),
                });
            }
            let bindings = parameters
                .records
                .iter()
                .enumerate()
                .map(|(position, formal)| {
                    let source = PlaceId::new(position as u64 + 1)
                        .ok_or_else(|| self.internal("structural formal identity overflow"))?;
                    Ok((source, self.exact_root(formal.place)?))
                })
                .collect::<Checked<Vec<_>>>()?;
            for clause in signature.requires.iter() {
                self.name_clause_contents(clause, &bindings, None)?;
            }
            // Name view extents on loop-head parameters so forwarded slice-length
            // invariants carry through intermediate states that do not read `.length`.
            for formal in &parameters.records {
                if self
                    .record_type(formal.structural_type)?
                    .shape
                    .descriptor_length_operation()
                    .is_some()
                {
                    let actual = self.exact_root(formal.place)?;
                    self.name_contents(actual, ValueType::record(formal.structural_type))?;
                }
            }
            // Reuse the entry SSA value for forwarded constant inputs across the loop.
            for (&slot, &entry_slot) in forwarded_consts
                .slots(*member)
                .iter()
                .zip(forwarded_consts.slots(id))
            {
                self.slots[slot] = entered_bindings[entry_slot];
            }
            self.heads.push(Head {
                member: *member,
                block,
                parameters: scalars,
                erased_parameters: parameters.erased,
                structural_parameters: parameters.records,
                bindings: self.slots.clone(),
            });
        }
        self.slots = entered_bindings;
        if separate_entry {
            // Separate entry keeps incoming permissions before entering the loop heads.
            for formal in &formals.records {
                if self
                    .record_type(formal.structural_type)?
                    .shape
                    .descriptor_length_operation()
                    .is_some()
                {
                    let actual = self.exact_root(formal.place)?;
                    self.name_contents(actual, ValueType::record(formal.structural_type))?;
                }
            }
            let body = terminal_check_tables::row(bodies, id, id, Construct::Machine)?;
            self.slot_types = std::borrow::Cow::Borrowed(&body.slots);
            self.begin_ranking(id)?;
            self.body(id, body)?;
        } else {
            // Name view extents and plain entry-only record scalar leaves on
            // forwarded loop-head parameters so inferred invariants can
            // reference entry inputs without emitting post-call snapshots for
            // unread mutable-borrow containers.
            for formal in &formals.records {
                let actual = self.exact_root(formal.place)?;
                let is_descriptor_view = self
                    .records
                    .primitive_value_type(formal.structural_type)
                    .is_none()
                    && self
                        .record_type(formal.structural_type)?
                        .shape
                        .descriptor_length_operation()
                        .is_some();
                if is_descriptor_view {
                    self.name_contents(actual, ValueType::record(formal.structural_type))?;
                    continue;
                }
                match formal.access {
                    StructuralAccess::Owned => {
                        self.name_record_field_contents_entry_only(
                            actual,
                            ValueType::record(formal.structural_type),
                            None,
                        )?;
                    }
                    StructuralAccess::SharedBorrow => {
                        self.name_record_field_contents_entry_only(
                            actual,
                            ValueType::record(formal.structural_type),
                            Some(1),
                        )?;
                    }
                    StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow => {}
                }
            }
            let entered = formals.scalars.iter().map(|formal| formal.id).collect();
            let erased = formals
                .erased
                .iter()
                .map(|formal| semantic_vocabulary::ScalarTerm::value(formal.id, formal.scalar_type))
                .collect();
            let structural = formals
                .records
                .iter()
                .map(|formal| terminal_psi::StructuralArgument::whole(formal.place, formal.access))
                .collect();
            self.arrive(
                id,
                entered,
                erased,
                structural,
                Vec::new(),
                SourceOrigin::Unpositioned(Unpositioned::MachineEntry),
                None,
                &[],
            )?;
        }
        for position in 0..self.heads.len() {
            let (member, block) = (self.heads[position].member, self.heads[position].block);
            let raw_body = terminal_check_tables::row(bodies, member, id, Construct::Machine)?;
            let body = match self.frame_types {
                Some(frame_types) => frame_types.rebind_body(id, member, raw_body),
                None => std::borrow::Cow::Borrowed(raw_body),
            };
            // Reset path facts at each head; only invariants carry facts across iterations.
            self.slot_types = match &body {
                std::borrow::Cow::Borrowed(body) => std::borrow::Cow::Borrowed(&body.slots),
                std::borrow::Cow::Owned(body) => std::borrow::Cow::Owned(body.slots.to_vec()),
            };
            self.slots = self.heads[position].bindings.clone();
            self.slots.resize(body.slots.len(), None);
            self.path.clear();
            self.enter(block);
            self.begin_ranking(member)?;
            self.body(member, &body)?;
        }
        Ok(())
    }

    fn internal(&self, detail: &str) -> Refusal {
        Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(
                self.id,
                self.current.map_or(Construct::Machine, Construct::Block),
            ),
            source_span: None,
            detail: format!("completion {detail}").into_boxed_str(),
            obligation: None,
        }
    }

    fn position(&self, index: usize) -> Checked<u32> {
        u32::try_from(index).map_err(|_| self.internal("position exceeds u32"))
    }

    fn uninitialized_register(&self, source: SourceOrigin) -> Refusal {
        reject(
            self.id,
            source,
            "assembly reads a register before an instruction or entry binding initialized it",
        )
    }

    fn slot_mut(&mut self, slot: usize) -> Checked<&mut Option<Bound>> {
        let id = self.id;
        self.slots.get_mut(slot).ok_or(Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(id, Construct::Machine),
            source_span: None,
            detail: Box::from("slot is past the end of this body"),
            obligation: None,
        })
    }

    fn slot_type(&self, slot: usize) -> Checked<ValueType> {
        self.slot_types.get(slot).copied().ok_or(Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(self.id, Construct::Machine),
            source_span: None,
            detail: Box::from("slot is past the end of this body"),
            obligation: None,
        })
    }

    fn value(&mut self, scalar_type: ScalarType, origin: ValueOrigin) -> ValueId {
        self.tables.values.push(ValueRow {
            scalar_type,
            origin,
            rigid: None,
        })
    }

    /// Allocates a rigid-type value using `RigidType::DECLARED_AS`.
    fn rigid_value(&mut self, rigid: RigidType, origin: ValueOrigin) -> ValueId {
        self.tables.values.push(ValueRow {
            scalar_type: RigidType::DECLARED_AS,
            origin,
            rigid: Some(rigid),
        })
    }

    fn obligation(
        &mut self,
        kind: ObligationKind,
        created_at: ProgramPoint,
        source: impl Into<terminal_check_tables::program::SourceOrigin>,
    ) -> ObligationId {
        let obligation = self
            .tables
            .obligations
            .push(ObligationRow { kind, created_at });
        self.sources.obligations.push(source.into());
        obligation
    }

    /// Records a core collection contract and creates one `CollectionRequirement`
    /// check per `requires` clause, returning the first check ID if any.
    fn collection_requirement(
        &mut self,
        contract: crate::body::CollectionContract,
        site: terminal_check_tables::obligations::ExecutionSite,
        point: ProgramPoint,
        collection_place: terminal_check_tables::ExactPlaceId,
        collection_length: Option<ValueId>,
        scalar_actuals: Vec<ValueId>,
        result_place: Option<terminal_check_tables::ExactPlaceId>,
        source: SourceOrigin,
    ) -> Checked<Option<ObligationId>> {
        let clause_count = contract.requires.len();
        let contract_id = self.tables.collection_contracts.push(
            terminal_check_tables::contracts::CollectionOperationContract {
                site,
                primitive: contract.primitive,
                terminal_obligation: None,
                point,
                collection_place,
                collection_length,
                extent: contract.extent,
                scalar_actuals,
                result_place,
                requires: contract.requires.to_vec(),
                ensures: contract.ensures.to_vec(),
                requirement_obligations: Vec::with_capacity(clause_count),
            },
        );
        let mut obligations = Vec::with_capacity(clause_count);
        for clause in 0..clause_count {
            let clause = self.position(clause)?;
            let obligation = self.obligation(
                ObligationKind::CollectionRequirement {
                    contract: contract_id,
                    clause,
                },
                point,
                source,
            );
            obligations.push(obligation);
        }
        let terminal_obligation = obligations.first().copied();
        if let Some(row) = self.tables.collection_contracts.get_mut(contract_id) {
            row.terminal_obligation = terminal_obligation;
            row.requirement_obligations = obligations;
        }
        Ok(terminal_obligation)
    }

    /// Moves a `RuntimeIndex` check (and its collection contract's checks) to
    /// `point` when the owning operation or terminator is emitted later.
    pub(super) fn reanchor_runtime_index_obligation(
        &mut self,
        obligation: ObligationId,
        point: ProgramPoint,
    ) -> Checked<()> {
        let Some(row) = self.tables.obligations.get_mut(obligation) else {
            return Err(self.internal("a runtime index obligation has no row"));
        };
        row.created_at = point;
        if let ObligationKind::CollectionRequirement { contract, .. } = row.kind {
            let obligations = {
                let Some(contract_row) = self.tables.collection_contracts.get_mut(contract) else {
                    return Err(self.internal("a collection requirement has no contract row"));
                };
                contract_row.point = point;
                contract_row.requirement_obligations.clone()
            };
            for req in obligations {
                let Some(req_row) = self.tables.obligations.get_mut(req) else {
                    return Err(self.internal("a collection contract requirement has no row"));
                };
                req_row.created_at = point;
            }
        }
        Ok(())
    }

    /// Adds `param == entry_input` to loop-head invariants whenever every edge
    /// forwards an integer machine input unchanged (so `ensures` can refer to it).
    fn forwarded_result_inputs(&mut self) -> Checked<()> {
        use semantic_vocabulary::ScalarTerm;
        if self.heads.is_empty() || self.signature.ensures.is_empty() {
            return Ok(());
        }
        let mut inputs = Vec::new();
        for clause in self.signature.ensures.iter() {
            clause.visit_value_ids(|value| {
                inputs.push(value);
            });
        }
        inputs.sort_unstable();
        inputs.dedup();
        let mut heads: Vec<_> = self
            .heads
            .iter()
            .map(|head| (head.block, head.parameters.as_slice()))
            .collect();
        heads.sort_unstable_by_key(|(block, _)| *block);
        let mut incoming_pairs: Vec<(ValueId, ValueId)> = Vec::new();
        let mut record = |block, arguments: &[ValueId]| {
            if let Ok(index) = heads.binary_search_by_key(&block, |(existing, _)| *existing) {
                let parameters = heads[index].1;
                for (&parameter, &source) in parameters.iter().zip(arguments) {
                    incoming_pairs.push((parameter, source));
                }
            }
        };
        for (_, block) in self.blocks.iter() {
            match &block.terminator {
                Some(Terminator::Jump {
                    target, arguments, ..
                }) => record(*target, arguments),
                Some(Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                }) => {
                    record(when_true.target, &when_true.arguments);
                    record(when_false.target, &when_false.arguments);
                }
                Some(
                    Terminator::EliminateEmpty { .. }
                    | Terminator::InvokeNoNormal { .. }
                    | Terminator::ExternalCompletion { .. }
                    | Terminator::StructuralCase { .. }
                    | Terminator::Return { .. }
                    | Terminator::ReturnUnit { .. }
                    | Terminator::ReturnStructural { .. }
                    | Terminator::Crash { .. }
                    | Terminator::PrivilegeExit { .. },
                )
                | None => {}
            }
        }
        if incoming_pairs.len() > 1 && !incoming_pairs.is_sorted_by_key(|&(parameter, _)| parameter)
        {
            incoming_pairs.sort_unstable_by_key(|&(parameter, _)| parameter);
        }
        let mut seen = SeenLoopValues::default();
        for head in &self.heads {
            let mut equalities = Vec::new();
            for &parameter in &head.parameters {
                let mut pending = vec![parameter];
                seen.clear();
                let mut origin = None;
                while let Some(value) = pending.pop() {
                    if !seen.insert(value) {
                        continue;
                    }
                    let start = incoming_pairs.partition_point(|&(existing, _)| existing < value);
                    if incoming_pairs
                        .get(start)
                        .is_some_and(|&(existing, _)| existing == value)
                    {
                        for &(existing, source) in &incoming_pairs[start..] {
                            if existing != value {
                                break;
                            }
                            pending.push(source);
                        }
                    } else if inputs.binary_search(&value).is_ok()
                        && self.tables.values.get(value).is_some_and(|row| {
                            row.rigid.is_none()
                                && matches!(row.origin, ValueOrigin::MachineParameter { .. })
                                && matches!(row.scalar_type, ScalarType::Integer(_))
                        })
                        && origin.is_none_or(|prev| prev == value)
                    {
                        origin = Some(value);
                    } else {
                        origin = None;
                        break;
                    }
                }
                if let Some(input) = origin {
                    let value_type = self
                        .tables
                        .values
                        .get(input)
                        .expect("known machine input")
                        .scalar_type;
                    equalities.push(canonical::equal(
                        ScalarTerm::value(parameter, value_type),
                        ScalarTerm::value(input, value_type),
                        self.id,
                    )?);
                }
            }
            if !equalities.is_empty() {
                if let Some(row) = self
                    .outputs
                    .invariants
                    .iter_mut()
                    .find(|row| row.header == head.block)
                {
                    equalities.push(std::mem::replace(&mut row.predicate, Proposition::Truth));
                    row.predicate = canonical::conjunction(equalities, self.id)?;
                } else {
                    self.outputs.invariants.push(ScalarBlockInvariant {
                        machine: self.id,
                        header: head.block,
                        predicate: canonical::conjunction(equalities, self.id)?,
                        arrivals: Vec::new(),
                    });
                }
            }
        }
        Ok(())
    }

    /// Creates one `ArrivalInvariant` check per incoming edge that passes
    /// runtime arguments or targets an invariant block (`control_flow.md`,
    /// `fact_validity.md`). Excludes dispatch arms, which bind from payloads.
    fn arrivals(&mut self) -> Checked<()> {
        let mut arrivals = Vec::new();
        for (_, draft) in self.blocks.iter() {
            let Some(terminator) = &draft.terminator else {
                continue;
            };
            let is_dispatch = matches!(terminator, terminal_psi::Terminator::StructuralCase { .. });
            for (edge, target) in terminator.successor_edges() {
                let has_runtime_arguments = terminator
                    .successors_with_runtime_arguments()
                    .any(|(arg_edge, _)| arg_edge == edge);
                let has_invariant = !is_dispatch
                    && self
                        .outputs
                        .invariants
                        .iter()
                        .any(|invariant| invariant.header == target);
                if !has_runtime_arguments && !has_invariant {
                    continue;
                }
                let source = self
                    .sources
                    .edges
                    .get(edge)
                    .ok_or_else(|| self.internal("an edge has no source row"))?;
                arrivals.push((edge, target, source));
            }
        }
        // Sort arrivals by `EdgeId` because Terminal Psi orders invariant arrivals that way.
        if arrivals.len() > 1 && !arrivals.is_sorted_by_key(|(edge, _, _)| *edge) {
            arrivals.sort_unstable_by_key(|(edge, _, _)| *edge);
        }
        for (edge, target, source) in arrivals {
            let obligation = self.obligation(
                ObligationKind::ArrivalInvariant { edge },
                ProgramPoint::Edge(edge),
                source,
            );
            // Attach arrival checks to declared head invariants (joins have no invariant row).
            for invariant in &mut self.outputs.invariants {
                if invariant.header == target {
                    invariant
                        .arrivals
                        .push(terminal_psi::ScalarBlockInvariantArrival { edge, obligation });
                }
            }
        }
        Ok(())
    }

    fn signature_header(
        self,
        contract: ContractId,
        formals: Formals,
        result: TerminalMachineResult,
        crash_routes: Vec<terminal_psi::CrashRouteBucket>,
    ) -> Checked<(MachineContract, Vec<Option<crate::body::Qualification>>)> {
        let ensures = self
            .signature
            .ensures
            .iter()
            .zip(&self.published)
            .map(|(proposition, obligation)| ContractClause {
                obligation: *obligation,
                proposition: proposition.clone(),
            })
            .collect();
        let outcome = Outcome {
            operational: self.signature.operational.published([false; 2]),
            completes_normally: true,
            crash_routes,
            service_reach: match &self.signature.reaches {
                crate::Ceiling::Authored(row) => row.clone(),
                crate::Ceiling::Inferred => Vec::new(),
            },
            synchronous_entries: match &self.signature.invokes {
                crate::Ceiling::Authored(row) => row.clone(),
                crate::Ceiling::Inferred => Vec::new(),
            },
        };
        let mut proof =
            contract_header(contract, self.signature, formals, result, ensures, &outcome);
        self.qualify_contract(&mut proof)?;
        Ok((proof, self.outputs.value_qualifications))
    }

    fn finish(
        mut self,
        entry: BlockId,
        formals: Formals,
        result: TerminalMachineResult,
        contract_id: ContractId,
        structural_types: &[terminal_psi::StructuralTypeDeclaration],
        structural_type_index: Option<
            &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
        >,
        type_tree_has_requires: &[bool],
        default_observations: &crate::lower::places::contents::DefaultObservationTable,
        scratch: &mut places::contents::MachineScratch,
    ) -> Checked<Lowered> {
        self.forwarded_result_inputs()?;
        self.arrivals()?;
        let mut drafts = std::mem::take(&mut self.blocks);
        let mut blocks = Vec::with_capacity(drafts.len());
        for position in 1..=drafts.len() as u64 {
            let block =
                BlockId::new(position).ok_or_else(|| self.internal("block identity overflow"))?;
            let draft = drafts
                .get_mut(block)
                .ok_or_else(|| self.internal("block is past the end"))?;
            // The builder grows geometrically. Release spare space before
            // these large rows survive through ownership and contract checks.
            draft.operations.shrink_to_fit();
            draft.structural_parameters.shrink_to_fit();
            draft.parameters.shrink_to_fit();
            let operations = std::mem::take(&mut draft.operations);
            let block_parameters = std::mem::take(&mut draft.parameters);
            let Some(terminator) = draft.terminator.take() else {
                return Err(self.internal("a block was left without a terminator"));
            };
            let mut block = Block::plain(block, block_parameters, terminator);
            block.erased_scalar_formals = std::mem::take(&mut draft.erased_scalar_formals).into();
            block.structural_parameters = std::mem::take(&mut draft.structural_parameters).into();
            block.assembly_exit = draft.assembly_exit.take();
            block.operations = operations.into();
            blocks.push(block);
        }
        drop(drafts);
        let ensures = self
            .signature
            .ensures
            .iter()
            .zip(&self.published)
            .map(|(proposition, obligation)| ContractClause {
                obligation: *obligation,
                proposition: proposition.clone(),
            })
            .collect();
        let outcome =
            terminal_check_tables::row(self.outcomes, self.id, self.id, Construct::Machine)?;
        let mut contract = contract_header(
            contract_id,
            self.signature,
            formals,
            result,
            ensures,
            outcome,
        );
        self.qualify_contract(&mut contract)?;
        // Number byte-literal declarations densely without gaps from other root kinds.
        let mut byte_literal_ordinal = 0;
        let structural_places = self
            .roots
            .iter()
            .map(|(id, (kind, _))| {
                let mut kind = *kind;
                if let StructuralPlaceKind::ByteSequenceLiteral {
                    declaration_ordinal,
                    ..
                } = &mut kind
                {
                    *declaration_ordinal = self.position(byte_literal_ordinal)?;
                    byte_literal_ordinal += 1;
                }
                Ok(StructuralPlaceDeclaration { id, kind })
            })
            .collect::<Checked<Vec<_>>>()?;
        if self.call_formations.len() > 1 && !self.call_formations.is_sorted_by_key(|row| row.site)
        {
            self.call_formations.sort_unstable_by_key(|row| row.site);
        }
        let mut machine = TerminalMachine {
            assembly_target_requirement: self.assembly_target_requirement,
            assembly_verbatim: self.assembly_verbatim,
            id: self.id,
            attachment: None,
            ranked_scc: None,
            structural_places: structural_places.into(),
            call_formations: std::mem::take(&mut self.call_formations).into(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry,
            blocks: blocks.into(),
            contract,
        };
        self.publish_rankings(&mut machine)?;
        self.name_clause_structural_reads(&machine)?;
        self.name_default_contents(
            &machine,
            structural_types,
            structural_type_index,
            type_tree_has_requires,
            default_observations,
            &mut scratch.defaults,
        )?;
        self.name_storage_contents(&machine, &mut scratch.snapshots)?;
        self.demanded_places.clear();
        scratch.demands = self.demanded_places;
        // Purely scalar machines leave place tables and write logs empty.
        Ok(Lowered {
            machine,
            tables: self.tables,
            sources: self.sources,
            packages: self.packages,
            outputs: self.outputs,
        })
    }
}

fn qualify_declaration_value(
    qualifications: &mut crate::qualifications::Qualifications,
    machine: MachineId,
    value_qualifications: &[Option<crate::body::Qualification>],
    value: &mut ValueDeclaration,
) -> Checked<()> {
    let qualification = value_qualifications
        .get((value.id.get() - 1) as usize)
        .copied()
        .flatten()
        .unwrap_or(crate::body::Qualification::NONE);
    value.qualifications = qualifications.scalar(machine, value.scalar_type, qualification)?;
    Ok(())
}

fn qualify_contract_declarations(
    qualifications: &mut crate::qualifications::Qualifications,
    machine: MachineId,
    value_qualifications: &[Option<crate::body::Qualification>],
    contract: &mut MachineContract,
) -> Checked<()> {
    for value in contract
        .parameters
        .iter_mut()
        .chain(&mut contract.erased_scalar_formals)
    {
        qualify_declaration_value(qualifications, machine, value_qualifications, value)?;
    }
    if let TerminalMachineResult::Scalar(value) = &mut contract.result {
        qualify_declaration_value(qualifications, machine, value_qualifications, value)?;
    }
    Ok(())
}

fn qualify_declaration_value_read_only(
    qualifications: &crate::qualifications::Qualifications,
    machine: MachineId,
    value_qualifications: &[Option<crate::body::Qualification>],
    value: &mut ValueDeclaration,
) -> Checked<bool> {
    let qualification = value_qualifications
        .get((value.id.get() - 1) as usize)
        .copied()
        .flatten()
        .unwrap_or(crate::body::Qualification::NONE);
    let Some(set_id) =
        qualifications.lookup_scalar_read_only(machine, value.scalar_type, qualification)?
    else {
        return Ok(false);
    };
    value.qualifications = set_id;
    Ok(true)
}

/// Applies already-interned scalar qualifications and precomputes return
/// qualification rows inside the parallel worker without mutating `qualifications`.
/// Any un-interned policy or qualification set stays deferred for deterministic
/// serial interning in `apply_machine_qualifications`.
pub(crate) fn preapply_machine_qualifications_read_only(
    lowered: &mut Lowered,
    qualifications: &crate::qualifications::Qualifications,
) -> Checked<()> {
    let id = lowered.machine.id;
    let mut uninterned_controls = Vec::new();
    for (scalar_type, qualification) in lowered.outputs.control_scalar_uses.drain(..) {
        if qualifications
            .lookup_scalar_read_only(id, scalar_type, qualification)?
            .is_none()
        {
            uninterned_controls.push((scalar_type, qualification));
        }
    }
    lowered.outputs.control_scalar_uses = uninterned_controls;

    let mut all_values_resolved = true;
    if lowered
        .outputs
        .value_qualifications
        .iter()
        .any(|entry| entry.is_some_and(|qualification| !qualification.is_none()))
    {
        for value in lowered
            .machine
            .contract
            .parameters
            .iter_mut()
            .chain(&mut lowered.machine.contract.erased_scalar_formals)
        {
            if !qualify_declaration_value_read_only(
                qualifications,
                id,
                &lowered.outputs.value_qualifications,
                value,
            )? {
                all_values_resolved = false;
            }
        }
        if let TerminalMachineResult::Scalar(value) = &mut lowered.machine.contract.result
            && !qualify_declaration_value_read_only(
                qualifications,
                id,
                &lowered.outputs.value_qualifications,
                value,
            )?
        {
            all_values_resolved = false;
        }
        for block in &mut lowered.machine.blocks {
            for value in block
                .parameters
                .iter_mut()
                .chain(&mut block.erased_scalar_formals)
            {
                if !qualify_declaration_value_read_only(
                    qualifications,
                    id,
                    &lowered.outputs.value_qualifications,
                    value,
                )? {
                    all_values_resolved = false;
                }
            }
            for operation in &mut block.operations {
                if let terminal_psi::OperationResult::Scalar(value) = &mut operation.result
                    && !qualify_declaration_value_read_only(
                        qualifications,
                        id,
                        &lowered.outputs.value_qualifications,
                        value,
                    )?
                {
                    all_values_resolved = false;
                }
            }
        }
    }
    if all_values_resolved {
        lowered.outputs.prepared_returns = qualifications
            .compute_return_qualifications(&lowered.machine, &lowered.outputs.coercions)?;
        lowered.outputs.qualifications_preapplied = true;
    }
    Ok(())
}

pub(crate) fn apply_machine_qualifications(
    lowered: &mut Lowered,
    qualifications: &mut crate::qualifications::Qualifications,
) -> Checked<()> {
    let id = lowered.machine.id;
    for (scalar_type, qualification) in lowered.outputs.control_scalar_uses.drain(..) {
        qualifications.scalar(id, scalar_type, qualification)?;
    }
    if lowered.outputs.qualifications_preapplied {
        qualifications
            .catalog
            .coercions
            .append(&mut lowered.outputs.coercions);
        qualifications
            .structural_changes
            .append(&mut lowered.outputs.structural_changes);
        let returns = std::mem::take(&mut lowered.outputs.prepared_returns);
        qualifications.append_return_qualifications(returns);
        return Ok(());
    }
    if lowered
        .outputs
        .value_qualifications
        .iter()
        .any(|entry| entry.is_some_and(|qualification| !qualification.is_none()))
    {
        qualify_contract_declarations(
            qualifications,
            id,
            &lowered.outputs.value_qualifications,
            &mut lowered.machine.contract,
        )?;
        for block in &mut lowered.machine.blocks {
            for value in block
                .parameters
                .iter_mut()
                .chain(&mut block.erased_scalar_formals)
            {
                qualify_declaration_value(
                    qualifications,
                    id,
                    &lowered.outputs.value_qualifications,
                    value,
                )?;
            }
            for operation in &mut block.operations {
                if let terminal_psi::OperationResult::Scalar(value) = &mut operation.result {
                    qualify_declaration_value(
                        qualifications,
                        id,
                        &lowered.outputs.value_qualifications,
                        value,
                    )?;
                }
            }
        }
    }
    let coercions_start = qualifications.catalog.coercions.len();
    qualifications
        .catalog
        .coercions
        .append(&mut lowered.outputs.coercions);
    qualifications
        .structural_changes
        .append(&mut lowered.outputs.structural_changes);
    qualifications.complete(&lowered.machine, coercions_start)?;
    Ok(())
}

fn mix_lower_key_u64(raw_value: u64) -> usize {
    let mut mixed = raw_value ^ (raw_value >> 30);
    mixed ^= (mixed & 0xFFFF_FFFF) << 27;
    mixed ^= mixed >> 31;
    mixed as usize
}

// Reuse the same row and slot storage across all parameters of a loop.
#[derive(Default)]
struct SeenLoopValues {
    entries: Vec<ValueId>,
    slots: IndexSlots,
}

impl SeenLoopValues {
    fn clear(&mut self) {
        self.entries.clear();
        self.slots.clear();
    }

    fn insert(&mut self, value: ValueId) -> bool {
        let location = self.slots.find(
            &self.entries,
            || mix_lower_key_u64(value.get()),
            |entry| *entry == value,
        );
        if matches!(location, Probe::Found(_)) {
            return false;
        }
        self.entries.push(value);
        self.slots.index_append(&self.entries, location, |entry| {
            mix_lower_key_u64(entry.get())
        });
        true
    }
}

#[cfg(test)]
mod tests {
    use super::{DemandedPlace, SeenLoopValues};
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};

    #[test]
    fn demanded_place_entry_only_upgrades_monotonely_on_real_demand() {
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mut place = DemandedPlace::default();
        assert!(!place.entry_only);
        assert!(place.record_content(u32_scalar, true));
        assert_eq!(place.content, Some(u32_scalar));
        assert!(place.entry_only);

        // Repeat speculative demand keeps `entry_only = true`.
        assert!(place.record_content(u32_scalar, true));
        assert!(place.entry_only);

        // Any real read upgrades `entry_only` to `false`.
        assert!(place.record_content(u32_scalar, false));
        assert!(!place.entry_only);

        // Later speculative demand never downgrades back to `entry_only = true`.
        assert!(place.record_content(u32_scalar, true));
        assert!(!place.entry_only);

        // Conflicting scalar type is refused.
        assert!(!place.record_content(u64_scalar, false));
    }

    #[test]
    fn clearing_loop_values_restarts_the_inline_set() {
        let mut seen = SeenLoopValues::default();
        for raw in (1u64..=64u64).rev() {
            assert!(seen.insert(ValueId::new(raw).unwrap()));
        }
        assert!(seen.slots.len() > 0);
        assert!(!seen.insert(ValueId::new(32).unwrap()));
        seen.clear();
        assert_eq!(seen.slots.len(), 0);
        assert!(seen.insert(ValueId::new(32).unwrap()));
        assert!(!seen.insert(ValueId::new(32).unwrap()));
    }
}
