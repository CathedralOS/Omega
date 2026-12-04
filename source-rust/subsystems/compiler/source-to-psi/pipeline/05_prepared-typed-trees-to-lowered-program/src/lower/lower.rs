/*
Lowering of one closed body to a Terminal Psi machine and its check tables.
Every identity is minted by pushing its row, so a `ValueId`, `EdgeId`,
`ObligationId`, `InvocationId` or root `PlaceId` is the same integer in the
module and in `MachineTables`, and each block, operation, edge and obligation
also gets a `MachineSources` row in lockstep. Records, their places and the
write log are in `places`.

Evaluation order is `wiki/spec/language/expressions.md`, "Evaluation
schedule": strict operands left then right, call arguments left to right,
`&&`/`||` evaluate the right operand only when the left does not decide, and
only the selected transition arm runs. Each operation is emitted after its
operands, so block order is evaluation order.

Obligations are created, never discharged:

- `OperationSafety` for each partial operation (control_flow.md: "Each
  partial operation still proves its own safety"). Partial means the
  operation's `integer_policy_bridge` has formation conditions; for `Exact`
  integers that is every add, subtract, multiply, divide, remainder and shift.
- `CallRequirement` per callee `requires` clause per call (fact_validity.md:
  "one exact obligation for every callee `requires` clause").
- `NormalGuarantee` per `ensures` clause per normal exit (control_flow.md:
  "All normal returns ... must establish the published guarantees.").
- `ArrivalInvariant` per edge that passes scalar or structural arguments to a block
  (control_flow.md: a block invariant has "one obligation for every actual
  incoming edge"). Short-circuit joins are the blocks that take them.
- `CrashCoverage` per crash site and cause (calls_and_outcomes.md: "The
  verifier proves every site guard from independent entry/CFG facts and
  checks same-cause coverage"). A site is a block whose terminator leaves
  without a successor (a `Crash` with its one cause, or an `InvokeNoNormal`
  with one obligation per cause among the callee's substituted routes), or a
  call operation whose callee may return and also publishes crash routes,
  again with one obligation per cause among the substituted routes.

Each is created at the point before the construct it guards: the program point
after the preceding operation, or the block entry when none precedes it.

A crash is a `Crash` terminator carrying its cause and its site guard: the
exact incoming conjunction of branch decisions on the path to it ("The guard
retains the exact incoming conjunction"), each stated as the branch value
equal to the Boolean its edge took. A call of a machine with no normal
completion is an `InvokeNoNormal` terminator: there is no normal successor to
return through ("A no-normal-result terminal transfer publishes no fictional
result or normal-return guarantee"). Both edges go to `Destination::NoNormal`.
*/

mod boundaries;
// Propagate a completed path without disguising it as a failed judgment.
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

mod calls;
pub(crate) use calls::publish_write_frames;
mod content_equations;
#[path = "control/control.rs"]
mod control;
mod join_reads;
pub(crate) mod machine_order;
pub(crate) mod operational;
mod operations;
mod packages;
pub(crate) mod places;
mod ranking;
pub(crate) mod suspension;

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

use self::places::{Bound, Records, Witness};
use crate::body::outcome::Outcome;
use crate::body::{Body, Signature, Signatures, Statement, ValueType};
use crate::canonical;
use crate::{MachineSources, SourceOrigin, Unpositioned, Unserved, refuse, reject};

#[derive(Debug)]
pub(crate) struct Lowered {
    pub machine: TerminalMachine,
    pub packages: terminal_psi::TerminalPackageCatalog,
    pub tables: MachineTables,
    /// The write log this machine was lowered with. Production drops it with
    /// the lowering; tests read it to see what each operation stored.
    #[cfg(test)]
    pub writes: Vec<places::WriteRow>,
    pub sources: MachineSources,
    pub designated: Vec<(OperationId, crate::DesignatedOperands)>,
    pub installed_interrupts: Vec<(OperationId, usize)>,
    pub source_calls: Vec<crate::source_state::SourceCallCorrespondence>,
    pub theorem_applications: Vec<terminal_psi::TheoremApplication>,
    pub theorem_citations: Vec<terminal_psi::TheoremCitation>,
    pub static_reach_applications: Vec<terminal_psi::static_reach::StaticReachApplication>,
    pub forwarded_calls: Vec<terminal_psi::ClosedForwardedCall>,
    pub source_constructions: Vec<(
        MachineId,
        OperationId,
        symbols::SymbolHandle,
        crate::source_state::expression::ExpressionHandle,
    )>,
    pub source_folded_calls: Vec<crate::source_state::SourceCallCorrespondence<EdgeId>>,
    /// The block invariant of each loop head whose member has a `requires`,
    /// in head order: rows of the module's `scalar_block_invariants`.
    pub invariants: Vec<ScalarBlockInvariant>,
    pub value_qualifications: Vec<Option<crate::body::Qualification>>,
    pub coercions: Vec<terminal_psi::ScalarQualificationCoercion>,
    pub structural_changes: Vec<terminal_psi::StructuralQualificationChange>,
    pub control_scalar_uses: Vec<(ScalarType, crate::body::Qualification)>,
}

/// One member of the call component being lowered as a loop: its head block
/// and the block parameters that stand for its scalar formals.
struct Head {
    member: MachineId,
    block: BlockId,
    parameters: Vec<ValueId>,
    erased_parameters: Vec<ValueDeclaration>,
    structural_parameters: Vec<StructuralParameterDeclaration>,
    /// Each authored formal keeps its own slot, whichever runtime lane it uses.
    bindings: Vec<Option<Bound>>,
}

/// Lowers machine `id`. `component` holds the members of its call component
/// when it lies on a call cycle (itself among them) and is empty otherwise;
/// `bodies` is read for those members only.
#[cfg(test)]
pub(crate) fn machine(
    id: MachineId,
    contract: ContractId,
    bodies: &IdTable<MachineId, Body>,
    component: &[MachineId],
    separate_entry: bool,
    signatures: Signatures<'_>,
    outcomes: &IdTable<MachineId, Outcome>,
    records: &Records<'_>,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    callables: &crate::callables::CallableNamespace,
    boundaries: &crate::declare::boundaries::BoundaryNamespace,
    requirement: bool,
    qualifications: &mut crate::qualifications::Qualifications,
) -> Checked<Lowered> {
    let mut lowered = machine_with_read_only_qualifications(
        id,
        contract,
        bodies,
        component,
        &[],
        separate_entry,
        &Default::default(),
        &Default::default(),
        signatures,
        outcomes,
        records,
        structural_types,
        callables,
        boundaries,
        requirement,
        &[],
        qualifications,
    )?;
    apply_machine_qualifications(&mut lowered, qualifications)?;
    Ok(lowered)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn machine_with_read_only_qualifications(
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
    )?;
    lowering.tables.realized_guarantees = realized_guarantees.to_vec();
    lowering.frame_types = Some(frame_types);
    lowering.non_tail_component = non_tail_component.to_vec();
    // A requirement is its formals, its result and its contract. It has no
    // block: the entry block opened above for those identities is dropped.
    if requirement {
        lowering.blocks = IdTable::default();
        lowering.sources.blocks = IdTable::default();
    } else if component.is_empty() {
        // Even an acyclic body must prove formation of its authored measure.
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
    let mut lowered = lowering.finish(entry, formals, result, contract, structural_types)?;
    terminal_check_tables::bindings::compact_projection_storage(&mut lowered.tables.places);
    Ok(lowered)
}

/// A signature's declarations, shared by named bodies and stored callable
/// contracts. This creates no named machine or implementation selection.
pub(crate) type SignatureHeader = crate::callables::headers::CallableHeader;

/// The same header preparation as an ordinary machine, without a body. The
/// context names an existing machine for diagnostics; it is not published as
/// the identity of the callable contract.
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
    // Standalone callable signatures have no published machine contract.
    // Actual requirements supply their allocated contract ID instead.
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

pub(crate) fn static_signature_header(
    context: MachineId,
    contract: ContractId,
    signature: &Signature,
    signatures: &IdTable<MachineId, Signature>,
    outcomes: &IdTable<MachineId, Outcome>,
    records: &Records<'_>,
    callables: &crate::callables::CallableNamespace,
    boundaries: &crate::declare::boundaries::BoundaryNamespace,
    qualifications: &mut crate::qualifications::Qualifications,
) -> Checked<SignatureHeader> {
    let policy = if matches!(signature.crashes, crate::body::CrashCeiling::Inferred) {
        crate::callables::headers::CallableCrashPolicy::Open
    } else {
        crate::callables::headers::CallableCrashPolicy::Closed
    };
    callable_header(
        context,
        contract,
        signature,
        signatures,
        outcomes,
        records,
        callables,
        boundaries,
        policy,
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
    // Header preparation constructs formals and the result without lowering
    // a body or looking up an invocation-specific public declaration.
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
        // effects.md: a requirement that omits `crashes` admits any
        // selection, so its header keeps the caller's open policy.
        crash_policy,
        scalar_parameters: proof.parameters.clone(),
        parameter_order: proof.parameter_order.clone(),
        structural_parameters: proof.structural_parameters.clone(),
        result: proof.result.clone(),
        proof,
    })
}

/// Resolve the same scalar and structural identities that the enclosing
/// signature uses. Formation has no executable call, block or result value.
pub(crate) fn clause_applications(
    id: MachineId,
    signature: &Signature,
    calls: &[terminal_check_tables::program::ClauseCall],
    signatures: Signatures<'_>,
    outcomes: &IdTable<MachineId, Outcome>,
    records: &Records<'_>,
    callables: &crate::callables::CallableNamespace,
    boundaries: &crate::declare::boundaries::BoundaryNamespace,
    qualifications: &crate::qualifications::Qualifications,
) -> Checked<terminal_check_tables::program::ClauseApplications> {
    let mut lowering = Lowering::new(
        id,
        signature,
        signatures,
        outcomes,
        records,
        callables,
        boundaries,
        &signature.parameters,
        qualifications,
    );
    let (mut formals, result) = lowering.formals()?;
    formals.scalars.append(&mut formals.erased);
    Ok(terminal_check_tables::program::ClauseApplications {
        diagnostic: id,
        inputs: formals.scalars,
        places: formals.records,
        result,
        calls: calls.to_vec(),
    })
}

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
    lowering.structural_types = structural_types;
    let entry = lowering.block(SourceOrigin::Unpositioned(Unpositioned::MachineEntry));
    let (formals, result) = lowering.formals()?;
    lowering.enter(entry);
    // One published identity per `ensures` clause, the one `ContractClause`
    // carries; every normal exit's guarantee names it.
    for clause in 0..signature.ensures.len() + signature.content_ensures.len() {
        let clause = lowering.position(clause)?;
        let published = lowering.obligation(
            ObligationKind::PublishedGuarantee { clause },
            ProgramPoint::BlockEntry(entry),
            SourceOrigin::Unpositioned(Unpositioned::MachineEntry),
        );
        lowering.published.push(published);
    }
    Ok((lowering, entry, formals, result))
}

/// A machine's formals in Terminal Psi's two lanes, and the authored order
/// that interleaves them.
#[derive(Default)]
struct Formals {
    scalars: Vec<ValueDeclaration>,
    records: Vec<StructuralParameterDeclaration>,
    order: Vec<BoundaryParameterKind>,
    /// The `[erased]` scalar formals, in position order: declared in the
    /// contract, absent from both runtime lanes and from `order`.
    erased: Vec<ValueDeclaration>,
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
        selected_application: None,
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
        requires: signature.requires.clone(),
        ensures,
        ..MachineContract::empty(id)
    }
}

/// Read a requirement's full header through the same formal construction as a
/// machine, without allocating a block or claiming a body. An omitted effect
/// clause stays open in the declared fields; it gains no empty-effect promise.
pub(crate) fn declaration_contract(
    caller: MachineId,
    id: ContractId,
    signature: &Signature,
    selected_body: Option<MachineId>,
    signatures: Signatures<'_>,
    outcomes: &IdTable<MachineId, Outcome>,
    records: &Records<'_>,
    callables: &crate::callables::CallableNamespace,
    qualifications: &mut crate::qualifications::Qualifications,
) -> Checked<MachineContract> {
    let selected = selected_body
        .map(|body| terminal_check_tables::row(outcomes, body, caller, Construct::Machine))
        .transpose()?;
    let outcome = Outcome {
        operational: signature
            .operational
            .published(selected.map_or([false; 2], |outcome| outcome.operational)),
        completes_normally: selected.is_none_or(|outcome| outcome.completes_normally),
        crash_routes: signature
            .declared_crash_routes()
            .or_else(|| selected.map(|outcome| outcome.crash_routes.as_slice()))
            .unwrap_or_default()
            .to_vec(),
        service_reach: match selected {
            Some(outcome) => outcome.service_reach.clone(),
            None => match &signature.reaches {
                crate::Ceiling::Authored(row) => row.clone(),
                crate::Ceiling::Inferred => Vec::new(),
            },
        },
        synchronous_entries: match &signature.invokes {
            crate::Ceiling::Authored(row) => row.clone(),
            crate::Ceiling::Inferred => selected
                .map(|outcome| outcome.synchronous_entries.clone())
                .unwrap_or_default(),
        },
    };
    let mut lowering = Lowering::new(
        caller,
        signature,
        signatures,
        outcomes,
        records,
        callables,
        signatures.boundaries,
        &signature.parameters,
        qualifications,
    );
    let (formals, result) = lowering.formals()?;
    let ensures = signature
        .ensures
        .iter()
        .enumerate()
        .map(|(position, proposition)| {
            let obligation = u64::try_from(position)
                .ok()
                .and_then(|position| position.checked_add(1))
                .and_then(ObligationId::new)
                .ok_or_else(|| lowering.internal("public guarantee coordinate overflow"))?;
            Ok(ContractClause {
                obligation,
                proposition: proposition.clone(),
            })
        })
        .collect::<Checked<Vec<_>>>()?;
    let mut contract = contract_header(id, signature, formals, result, ensures, &outcome);
    if selected.is_some() {
        contract.declared_service_reach = Some(outcome.service_reach.clone());
    }
    // A declaration publishes its normal-result memberships with its
    // content equations, as a machine does, so a conservation law over
    // `result in D` finds the domain it observes.
    lowering.qualify_contract(&mut contract)?;
    let value_qualifications = lowering.value_qualifications;
    qualify_contract_declarations(qualifications, caller, &value_qualifications, &mut contract)?;
    Ok(contract)
}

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
            callables,
            boundaries,
            roots: IdTable::default(),
            demanded_contents: Vec::new(),
            demanded_cases: Vec::new(),
            path: Vec::new(),
            tables: MachineTables::default(),
            pending_collection_contracts: Vec::new(),
            writes: Vec::new(),
            sources: MachineSources::default(),
            designated: Vec::new(),
            installed_interrupts: Vec::new(),
            source_calls: Vec::new(),
            static_reach_applications: Vec::new(),
            forwarded_calls: Vec::new(),
            packages: Default::default(),
            package_uses: Default::default(),
            source_constructions: Vec::new(),
            source_folded_calls: Vec::new(),
            theorem_applications: Vec::new(),
            theorem_citations: Vec::new(),
            call_formations: Vec::new(),
            blocks: IdTable::default(),
            operation_locations: IdTable::default(),
            scalar_constants: terminal_semantics::ScalarConstants::default(),
            current: None,
            point: None,
            slots: vec![None; slot_types.len()],
            erased_applications: Vec::new(),
            place_value_indices: std::collections::HashMap::new(),
            selected: Vec::new(),
            observed: Vec::new(),
            statement_temporaries: Vec::new(),
            scalar_subjects: Vec::new(),
            slot_types: std::borrow::Cow::Borrowed(slot_types),
            slot_homes: &[],
            join_reads: None,
            qualifications,
            value_qualifications: Vec::new(),
            coercions: Vec::new(),
            structural_changes: Vec::new(),
            control_scalar_uses: Vec::new(),
            published: Vec::new(),
            heads: Vec::new(),
            invariants: Vec::new(),
            borrowed_roots: Vec::new(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            owns_body: true,
            fallthrough: None,
            block_ranks: IdTable::default(),
            active_rank: None,
            member_rank_bounds: Vec::new(),
            successor_ranks: Vec::new(),
            assembly_rank_transfers: Vec::new(),
            non_tail_component: Vec::new(),
        }
    }
}

impl Lowering<'_> {
    /// A body and an interface declare the same scalar and storage formals.
    /// Construct those identities once without inventing executable blocks
    /// or guarantees for a bodyless declaration.
    /// Machine entries and loop heads bind the same authored formals. Only
    /// their declaration site differs; access and multiplicity stay unchanged.
    fn parameter_formals(
        &mut self,
        signature: &Signature,
        block: Option<BlockId>,
    ) -> Checked<Formals> {
        let mut formals = Formals::default();
        let formal_values = signature.formal_values();
        for (position, value_type) in signature.parameters.iter().enumerate() {
            if signature.is_erased(position) {
                continue;
            }
            // A borrowed formal is a root place holding the caller's storage for
            // the activation, declared with the reference's access; what it
            // holds at entry is entry content. A scalar referent is a place of
            // its primitive type, read and stored like a home.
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
                // The referent's domains live on the formal place itself when
                // the referent row is a bare carrier (records and plain scalar
                // homes). Only a pre-qualified primitive array row keeps them
                // in the scalar catalog instead.
                let (qualifications, projected_qualifications) = if scalar
                    && self
                        .records
                        .primitive_value_type(referent)
                        .is_some_and(|known| !known.qualification().is_none())
                {
                    (Vec::new(), Vec::new())
                } else {
                    self.memberships(referent, value_type.qualification())?
                };
                formals.records.push(StructuralParameterDeclaration {
                    place,
                    position: lane,
                    structural_type: referent,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: places::borrowed_access(borrowed.access),
                    qualifications,
                    projected_qualifications,
                    additional_input_qualifications: Vec::new(),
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
                // A formal of a rigid type is a value like a scalar formal: it
                // has an identity, a call passes it, and nothing is known of it.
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
                            position: self.position(position)?,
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
                    // Clause propositions name each value formal by the
                    // identity `body::formal_values` gives it.
                    if block.is_none() && formal_values.get(position) != Some(&Some(value)) {
                        return Err(self.internal("scalar formals are not the first values"));
                    }
                    formals.scalars.push(declaration(value, scalar_type));
                    self.qualify(value, value_type.qualification())?;
                    formals.order.push(BoundaryParameterKind::Scalar);
                    *self.slot_mut(position)? = Some(Bound::Scalar(value));
                }
                // A record formal is a root place the machine owns for the
                // activation; what it holds at entry is entry content.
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
                    // Clause terms name the `k`-th record formal as place
                    // `k + 1` (`Signature::requires`).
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
                        qualifications,
                        projected_qualifications,
                        additional_input_qualifications: Vec::new(),
                    });
                    formals.order.push(BoundaryParameterKind::Structural);
                    *self.slot_mut(position)? = Some(Bound::Record(place));
                }
            }
        }
        if let Some(block) = block {
            for &position in &signature.erased {
                let Some(ValueType::Scalar(scalar_type, _)) =
                    signature.parameters.get(position).copied()
                else {
                    return Err(refuse(
                        self.id,
                        Construct::Machine,
                        Unserved::Parameter("erased parameter of a data type"),
                    ));
                };
                let lane = self.position(formals.scalars.len() + formals.erased.len())?;
                let value = self.value(
                    scalar_type,
                    ValueOrigin::BlockParameter {
                        block,
                        position: lane,
                    },
                );
                formals.erased.push(declaration(value, scalar_type));
                self.qualify(value, signature.parameters[position].qualification())?;
                *self.slot_mut(position)? = Some(Bound::Erased(Witness::Value(value, scalar_type)));
            }
            let target = self.blocks.get_mut(block).ok_or_else(|| Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(self.id, Construct::Block(block)),
                source_span: None,
                detail: String::from("a parameter block is missing"),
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
        // The scalar result pseudo-value comes right after the scalar formals,
        // which is how `ensures` clauses name `result` (`Signature::result`). A
        // record result is the machine's result place, a root of its own.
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
                    qualifications,
                    projected_qualifications,
                    reference_sources: Vec::new(),
                })
            }
        };
        // The erased scalar formals come after the result pseudo-value. Each is
        // an invocation formal with a value identity and no runtime lane:
        // Terminal Psi declares it in the contract, not among the parameters
        // (`source-rust/subsystems/compiler/psi/artifact/wire/encoding.md`: "Erased formals occupy no tag").
        for position in &signature.erased {
            let Some(ValueType::Scalar(scalar_type, _)) =
                signature.parameters.get(*position).copied()
            else {
                return Err(refuse(
                    self.id,
                    Construct::Machine,
                    Unserved::Parameter("erased parameter of a data type"),
                ));
            };
            let value = self.value(
                scalar_type,
                ValueOrigin::MachineParameter {
                    position: self.position(*position)?,
                },
            );
            if formal_values.get(*position) != Some(&Some(value)) {
                return Err(self.internal("erased formals do not follow the result"));
            }
            formals.erased.push(declaration(value, scalar_type));
            self.qualify(value, signature.parameters[*position].qualification())?;
            *self.slot_mut(*position)? = Some(Bound::Erased(Witness::Value(value, scalar_type)));
        }
        let bindings: Vec<_> = formals
            .records
            .iter()
            .map(|formal| {
                self.exact_root(formal.place)
                    .map(|exact| (formal.place, exact))
            })
            .collect::<Checked<_>>()?;
        // A declared crash guard reads the inputs at entry like a `requires`,
        // so its leaves are named even when the body never reads them.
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
    callables: &'a crate::callables::CallableNamespace,
    boundaries: &'a crate::declare::boundaries::BoundaryNamespace,
    qualifications: &'a crate::qualifications::Qualifications,
    /// Complete declared types indexed by the values this lowering minted.
    /// Synthetic proof temporaries have no qualification; expression results
    /// and formals set theirs through the same owner before publication.
    value_qualifications: Vec<Option<crate::body::Qualification>>,
    coercions: Vec<terminal_psi::ScalarQualificationCoercion>,
    structural_changes: Vec<terminal_psi::StructuralQualificationChange>,
    control_scalar_uses: Vec<(ScalarType, crate::body::Qualification)>,
    /// What each root place is and the record type it holds, indexed by its
    /// `PlaceId`: the machine's structural place declarations.
    roots: IdTable<PlaceId, (StructuralPlaceKind, StructuralTypeId)>,
    /// Scalar leaves requested by operations and clauses, indexed by exact
    /// place. Final lowering allocates their entry and returned snapshots.
    demanded_contents: Vec<Option<ScalarType>>,
    /// Sum places whose case is requested at the same boundaries as
    /// `demanded_contents`, by exact place, with the sum's type. Final
    /// lowering names one Boolean per declared case of each.
    demanded_cases: Vec<Option<StructuralTypeId>>,
    /// The branch decisions on the path to the open block, in program order:
    /// each the branch value equal to the Boolean its edge took. Every arm
    /// completes the machine, and a short-circuit or `match` rejoins its
    /// own branches, so the path to a statement is one sequence. A case a
    /// dispatch selected is not such a decision and is not here; see
    /// `selected`.
    path: Vec<Proposition>,
    tables: MachineTables,
    pending_collection_contracts: Vec<crate::body::CollectionContract>,
    /// What each operation stored and where, in program order
    /// (`places::WriteRow`). Lowering scratch: no stage after this one
    /// reads it.
    writes: Vec<places::WriteRow>,
    sources: MachineSources,
    designated: Vec<(OperationId, crate::DesignatedOperands)>,
    installed_interrupts: Vec<(OperationId, usize)>,
    packages: terminal_psi::TerminalPackageCatalog,
    package_uses: packages::PackageUses,
    source_calls: Vec<crate::source_state::SourceCallCorrespondence>,
    theorem_applications: Vec<terminal_psi::TheoremApplication>,
    theorem_citations: Vec<terminal_psi::TheoremCitation>,
    static_reach_applications: Vec<terminal_psi::static_reach::StaticReachApplication>,
    forwarded_calls: Vec<terminal_psi::ClosedForwardedCall>,
    source_constructions: Vec<(
        MachineId,
        OperationId,
        symbols::SymbolHandle,
        crate::source_state::expression::ExpressionHandle,
    )>,
    source_folded_calls: Vec<crate::source_state::SourceCallCorrespondence<EdgeId>>,
    call_formations: Vec<terminal_psi::CallFormation>,
    blocks: IdTable<BlockId, Draft>,
    /// Coordinates of emitted operations in this in-progress machine. A call
    /// reads exact scalar definitions without rescanning all earlier blocks.
    operation_locations: IdTable<OperationId, Option<(BlockId, usize)>>,
    scalar_constants: terminal_semantics::ScalarConstants,
    /// The open block, `None` once it is terminated and no block is entered.
    current: Option<BlockId>,
    /// The program point after the last thing emitted in `current`.
    point: Option<ProgramPoint>,
    slots: Vec<Option<Bound>>,
    erased_applications: Vec<semantic_vocabulary::ScalarTerm>,
    /// Captured erased value-index terms per structural root, so reassigning
    /// a mutable runtime-indexed local checks against its original index.
    place_value_indices: std::collections::HashMap<
        (PlaceId, semantic_vocabulary::StructuralFieldId),
        semantic_vocabulary::ScalarTerm,
    >,
    /// The dispatch arms the open block lies in, outermost first: for a case
    /// arm the sum it selected on, the case, and the block parameter each
    /// scalar payload field arrived as.
    selected: Vec<places::Chosen>,
    observed: Vec<places::Located>,
    /// Anonymous `OwnedTemporary` roots materialized during the current
    /// statement, in creation order, retired in reverse order when the
    /// statement completes without retaining a reference into them.
    statement_temporaries: Vec<PlaceId>,
    scalar_subjects: Vec<(
        arena::Handle<crate::source_state::expression::CompletedValueCapture>,
        ValueId,
    )>,
    /// The declared type of each slot, as the body states it.
    slot_types: std::borrow::Cow<'a, [ValueType]>,
    slot_homes: &'a [Option<StructuralTypeId>],
    join_reads: Option<join_reads::JoinReads>,
    /// The `PublishedGuarantee` of each `ensures` clause, by position: the
    /// identity Terminal Psi's `ContractClause` holds.
    published: Vec<ObligationId>,
    /// The loop heads of this machine's call component, in member order;
    /// empty for a machine on no call cycle.
    heads: Vec<Head>,
    invariants: Vec<ScalarBlockInvariant>,
    /// The roots of this machine's borrowed formals: storage the caller
    /// lent, in increasing place order. Formals allocate roots in that order.
    /// A loan of a place beneath one reborrows the incoming loan
    /// (`Lender::Incoming`) rather than lending owned storage.
    borrowed_roots: Vec<(PlaceId, StructuralAccess)>,
    /// Only the machine that declares a body publishes its source advisories.
    /// Other members of a terminal call cycle also contain its executable blocks.
    owns_body: bool,
    assembly_target_requirement: RegisterTargetApplicability,
    /// The block a guarded arm's guard turns away to, when nothing has been
    /// lowered into it yet: an unguarded arm that begins there is taken
    /// only on that edge and is an authored branch too.
    fallthrough: Option<crate::Branch>,
    /// A state-head measure remains the same observation in its implementation
    /// blocks. Tail transfers separately measure the successor's actual values.
    block_ranks: IdTable<BlockId, Option<Vec<terminal_psi::TerminalIntegerRankValue>>>,
    active_rank: Option<Vec<terminal_psi::TerminalIntegerRankValue>>,
    member_rank_bounds: Vec<terminal_psi::TerminalIntegerRankValue>,
    successor_ranks: Vec<(
        BlockId,
        MachineId,
        Vec<terminal_psi::TerminalIntegerRankValue>,
    )>,
    /// Each edge into a ranked `asm machine` block, from its source block to
    /// its target, with the register value it passes as the target's rank.
    assembly_rank_transfers: Vec<(
        BlockId,
        BlockId,
        Vec<terminal_psi::TerminalIntegerRankValue>,
    )>,
    /// Members of this machine's non-tail ranked recursive component during
    /// compile-time evaluation. Empty for runtime lowering and acyclic machines.
    non_tail_component: Vec<MachineId>,
}

/// What lowering an evaluation reached: its result, or the expression with
/// no normal result at which every path of it ended.
#[derive(Debug)]
pub(super) enum Reached<T> {
    Value(T),
    Ended(SourceOrigin),
}

/// An ended path is a successful lowering outcome, not a refusal.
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
    /// A root place holding the record value, which nothing else names.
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
        arguments,
        erased_arguments: Vec::new(),
        erased_proof_arguments: Vec::new(),
        structural_arguments: Vec::new(),
        cleanup_actions: Vec::new(),
    }
}

impl<'a> Lowering<'a> {
    /// A real owned value whose declared domain excludes every inhabitant.
    /// A borrowed referent, provider attachment or result placeholder is not
    /// such a value and cannot eliminate its consumer's continuation.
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

    fn qualify(
        &mut self,
        value: ValueId,
        qualification: crate::body::Qualification,
    ) -> Checked<()> {
        self.value_qualifications
            .resize(self.tables.values.len(), None);
        let slot = usize::try_from(value.get() - 1)
            .ok()
            .and_then(|index| self.value_qualifications.get_mut(index))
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

    /// Lowers one body's statements into the open block, and the implicit
    /// Unit completion when they fall off the end.
    ///
    /// `wiki/spec/language/state_contracts.md`, "Statements after a call
    /// that never returns": "When checked call information excludes normal
    /// return, the call has no normal successor." A statement every path of
    /// which ends at such a call, written as the statement itself or inside
    /// its expression (`let x: u32 = never();`), ends the body there, and
    /// the statements after it are not lowered: "Unreachable statements
    /// contribute no executed continuation, no synthetic Unit result, no
    /// cleanup edge after the call, no ownership frontier, and no `ensures`
    /// fact handed to a surviving continuation", and they owe "no fresh
    /// proofs, resources or ownership dispositions". They are source all the
    /// same, and the stages before this one checked their names and types
    /// and the reader read them. The evidence is the callee's outcome
    /// (`completes_normally`): a callee some path of which returns keeps its
    /// continuation, and so does a statement some path of which goes on past
    /// the call (the right operand of `&&`, one arm of a `match`).
    fn body(&mut self, member: MachineId, body: &Body) -> Checked<()> {
        self.owns_body = member == self.id;
        // Recursive transition heads can contribute several source bodies to one Psi machine.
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
        self.fallthrough = None;
        self.slot_homes = self.records.slot_homes(member, self.id)?;
        let entry = self.current()?;
        let source = self
            .sources
            .blocks
            .get(entry)
            .copied()
            .ok_or_else(|| self.internal("a body entry has no source correspondence"))?;
        let source = match source {
            terminal_check_tables::program::SourceOrigin::Authored(span) => {
                SourceOrigin::Authored(span)
            }
            terminal_check_tables::program::SourceOrigin::Unpositioned(reason) => {
                SourceOrigin::Unpositioned(reason)
            }
        };
        // By-value formals are already bound here. Place them in their
        // homes before a branch can borrow or write them. A local gets its
        // home at its initializer.
        for (slot, home) in self.slot_homes.iter().copied().enumerate() {
            if let (Some(home), Some(Bound::Scalar(value))) = (home, *self.slot_mut(slot)?) {
                let qualification = self.slot_type(slot)?.qualification();
                let place = self.establish_home(value, home, qualification, source)?;
                *self.slot_mut(slot)? = Some(Bound::Home(place));
            }
        }
        let mut statements = body.statements.iter();
        while let Some(statement) = statements.next() {
            let lowered = self.statement(statement)?;
            let Reached::Ended(call) = lowered else {
                continue;
            };
            // An erased binding evaluates nothing, so it is no executable
            // statement and none is reported for it.
            let first = statements.find_map(|statement| match statement {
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
                    // Only a Unit result permits implicit Unit completion.
                    // An unfinished value body supplies neither a result nor
                    // a checked non-returning completion.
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

    /// Lowers the call component of machine `id` as a loop inside its graph.
    ///
    /// `wiki/spec/terminal-psi/control_flow.md`: "Constant-stack terminal
    /// cycles may become block backedges". Each member gets one head block
    /// whose parameters are its scalar formals, and its body is lowered once
    /// beneath it. The entry normally jumps to `id`'s own head; a separate
    /// first body instead checks its incoming permissions before any cyclic
    /// head joins them with local arrivals. Terminal member calls still jump
    /// to those heads (`control`, `arrive`). The entry itself is not a head:
    /// "The machine entry cannot carry a row: invocation supplies the
    /// machine's declared preconditions rather than an explicit control-flow
    /// edge."
    ///
    /// A member's `requires`, over its head's parameters, is that head's
    /// block invariant (control_flow.md: "A scalar block invariant is a
    /// semantic row identifying a machine, destination block, scalar
    /// predicate, and one obligation for every actual incoming edge."),
    /// because `wiki/spec/language/state_contracts.md` requires it of every
    /// arrival: "Machine `requires` applies at every invocation, including
    /// terminal and recursive calls."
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
                for clause in &signature.requires {
                    clauses.push(canonical::substitute_parameters(
                        clause,
                        &clause_scalars,
                        &roots,
                        &self.tables.values,
                        id,
                    )?);
                }
                self.invariants.push(ScalarBlockInvariant {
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
            for clause in &signature.requires {
                self.name_clause_contents(clause, &bindings, None)?;
            }
            // An unchanged const still denotes the invocation's input. Its
            // nominal storage and every ordinary call in the loop use that
            // same SSA value. The head and its arrivals retain every formal.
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
            // The actual invocation keeps its incoming permissions here.
            // Cyclic arrivals still enter the complete ordinary head graph.
            let body = terminal_check_tables::row(bodies, id, id, Construct::Machine)?;
            self.slot_types = std::borrow::Cow::Borrowed(&body.slots);
            self.begin_ranking(id)?;
            self.body(id, body)?;
        } else {
            // The invocation forwards these values into its first head without
            // a source-level read. Name their scalar leaves just as an ordinary
            // call capture does, so inferred head requirements can observe the
            // exact invocation input. These names supply no predicates.
            for formal in &formals.records {
                let actual = self.exact_root(formal.place)?;
                self.name_contents(actual, ValueType::record(formal.structural_type))?;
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
            // Every head binds its own arguments. Branch facts from a prior
            // invocation cannot enter the next one without an invariant.
            self.slot_types = match &body {
                std::borrow::Cow::Borrowed(body) => std::borrow::Cow::Borrowed(&body.slots),
                std::borrow::Cow::Owned(body) => std::borrow::Cow::Owned(body.slots.clone()),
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
            reason: RefusalReason::Unsupported,
            site: terminal_check_tables::RefusalSite::Machine(
                self.id,
                self.current.map_or(Construct::Machine, Construct::Block),
            ),
            source_span: None,
            detail: format!("completion {detail}"),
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
            detail: String::from("slot is past the end of this body"),
            obligation: None,
        })
    }

    fn slot_type(&self, slot: usize) -> Checked<ValueType> {
        self.slot_types.get(slot).copied().ok_or(Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(self.id, Construct::Machine),
            source_span: None,
            detail: String::from("slot is past the end of this body"),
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

    /// A value of a rigid type: declared with the stand-in the lowered form
    /// needs, and marked rigid in its row.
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

    /// Record one core collection operation contract and mint one
    /// `CollectionRequirement` obligation per `requires` clause at `point`.
    /// Returns the first requirement obligation (the Terminal Psi bound
    /// obligation when `requires` is non-empty).
    #[allow(clippy::too_many_arguments)]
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
                requires: contract.requires,
                ensures: contract.ensures,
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

    /// Re-anchor one `RuntimeIndex` obligation (and every requirement clause of
    /// its backing `CollectionOperationContract`) to `point`, used when the
    /// owning operation or terminator is emitted after later arguments or
    /// ranking observations advance `self.point`.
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

    /// A loop head can still observe a machine input when every transfer
    /// forwards that exact scalar. State the equality at the head so that
    /// ordinary arrival checking must prove it, including on every backedge.
    fn forwarded_result_inputs(&mut self) -> Checked<()> {
        use semantic_vocabulary::ScalarTerm;
        use std::collections::{BTreeMap, BTreeSet};
        if self.heads.is_empty() || self.signature.ensures.is_empty() {
            return Ok(());
        }
        let mut inputs = BTreeSet::new();
        for clause in &self.signature.ensures {
            clause.visit_value_ids(|value| {
                inputs.insert(value);
            });
        }
        let heads: BTreeMap<_, _> = self
            .heads
            .iter()
            .map(|head| (head.block, &head.parameters))
            .collect();
        let mut incoming = BTreeMap::<ValueId, Vec<ValueId>>::new();
        let mut record = |block, arguments: &[ValueId]| {
            if let Some(parameters) = heads.get(&block) {
                for (&parameter, &source) in parameters.iter().zip(arguments) {
                    incoming.entry(parameter).or_default().push(source);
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
                _ => {}
            }
        }
        for head in &self.heads {
            let mut equalities = Vec::new();
            for &parameter in &head.parameters {
                let mut pending = vec![parameter];
                let mut seen = BTreeSet::new();
                let mut origin = None;
                while let Some(value) = pending.pop() {
                    if !seen.insert(value) {
                        continue;
                    }
                    if let Some(arguments) = incoming.get(&value) {
                        pending.extend(arguments.iter().copied());
                    } else if inputs.contains(&value)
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
                    let ty = self
                        .tables
                        .values
                        .get(input)
                        .expect("known machine input")
                        .scalar_type;
                    equalities.push(canonical::equal(
                        ScalarTerm::value(parameter, ty),
                        ScalarTerm::value(input, ty),
                        self.id,
                    )?);
                }
            }
            if !equalities.is_empty() {
                if let Some(row) = self
                    .invariants
                    .iter_mut()
                    .find(|row| row.header == head.block)
                {
                    equalities.push(std::mem::replace(&mut row.predicate, Proposition::Truth));
                    row.predicate = canonical::conjunction(equalities, self.id)?;
                } else {
                    self.invariants.push(ScalarBlockInvariant {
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

    /// A scalar or structural argument-passing edge owes `ArrivalInvariant`
    /// at that edge. control_flow.md requires "one obligation for every
    /// actual incoming edge", and fact_validity.md requires:
    /// "Every arrival must check before the destination predicate can justify
    /// downstream obligations." Only a `Jump` or a `Conditional` successor
    /// passes arguments; a dispatch arm's parameters are bound from the
    /// payload (`Justification::DispatchBinding`), not by an argument. The
    /// predicate is the checker's; lowering only names the arrivals.
    fn arrivals(&mut self) -> Checked<()> {
        let mut arrivals = Vec::new();
        for (_, draft) in self.blocks.iter() {
            let Some(terminator) = &draft.terminator else {
                continue;
            };
            let is_dispatch = matches!(terminator, terminal_psi::Terminator::StructuralCase { .. });
            for (edge, target) in terminator.successor_edges() {
                let has_runtime_args = terminator
                    .successors_with_runtime_arguments()
                    .any(|(arg_edge, _)| arg_edge == edge);
                let has_invariant = !is_dispatch
                    && self
                        .invariants
                        .iter()
                        .any(|invariant| invariant.header == target);
                if !has_runtime_args && !has_invariant {
                    continue;
                }
                let source = *self
                    .sources
                    .edges
                    .get(edge)
                    .ok_or_else(|| self.internal("an edge has no source row"))?;
                arrivals.push((edge, target, source));
            }
        }
        // Blocks are not numbered in edge order: a loop head reached by a
        // back edge from a block drafted earlier than its entry edge's source
        // would list its arrivals out of order. Terminal Psi keeps each
        // invariant's arrivals in increasing `EdgeId` order, so name them in
        // that order here.
        arrivals.sort_unstable_by_key(|(edge, _, _)| *edge);
        for (edge, target, source) in arrivals {
            let obligation = self.obligation(
                ObligationKind::ArrivalInvariant { edge },
                ProgramPoint::Edge(edge),
                source,
            );
            // A loop head's declared invariant lists every arrival it owes;
            // a join's predicate is the checker's and has no row here.
            for invariant in &mut self.invariants {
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
        Ok((proof, self.value_qualifications))
    }

    fn finish(
        mut self,
        entry: BlockId,
        formals: Formals,
        result: TerminalMachineResult,
        contract_id: ContractId,
        structural_types: &[terminal_psi::StructuralTypeDeclaration],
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
            let operations = std::mem::take(&mut draft.operations);
            let block_parameters = std::mem::take(&mut draft.parameters);
            let Some(terminator) = draft.terminator.take() else {
                return Err(self.internal("a block was left without a terminator"));
            };
            let mut block = Block::plain(block, block_parameters, terminator);
            block.erased_scalar_formals = std::mem::take(&mut draft.erased_scalar_formals);
            block.structural_parameters = std::mem::take(&mut draft.structural_parameters);
            block.assembly_exit = draft.assembly_exit.take();
            block.operations = operations;
            blocks.push(block);
        }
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
        // Literal ordinals enumerate literals, while roots also include
        // records, parameters and operation results. Number the declarations
        // once here so those interleaved roots cannot leave literal gaps.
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
        self.call_formations.sort_unstable_by_key(|row| row.site);
        let mut machine = TerminalMachine {
            assembly_target_requirement: self.assembly_target_requirement,
            id: self.id,
            attachment: None,
            ranked_scc: None,
            structural_places,
            call_formations: std::mem::take(&mut self.call_formations),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry,
            blocks,
            contract,
        };
        self.publish_rankings(&mut machine)?;
        self.name_clause_structural_reads(&machine)?;
        self.name_default_contents(&machine, structural_types)?;
        self.name_storage_contents(&machine)?;
        // A scalar machine has no structural place, so its place and root
        // tables and its write log are empty; `places` filled them for every record.
        Ok(Lowered {
            machine,
            tables: self.tables,
            #[cfg(test)]
            writes: self.writes,
            sources: self.sources,
            designated: self.designated,
            installed_interrupts: self.installed_interrupts,
            source_calls: self.source_calls,
            theorem_applications: self.theorem_applications,
            theorem_citations: self.theorem_citations,
            static_reach_applications: self.static_reach_applications,
            forwarded_calls: self.forwarded_calls,
            packages: self.packages,
            source_constructions: self.source_constructions,
            source_folded_calls: self.source_folded_calls,
            invariants: self.invariants,
            value_qualifications: self.value_qualifications,
            coercions: self.coercions,
            structural_changes: self.structural_changes,
            control_scalar_uses: self.control_scalar_uses,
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

pub(crate) fn apply_machine_qualifications(
    lowered: &mut Lowered,
    qualifications: &mut crate::qualifications::Qualifications,
) -> Checked<()> {
    let id = lowered.machine.id;
    for (scalar_type, qualification) in lowered.control_scalar_uses.drain(..) {
        qualifications.scalar(id, scalar_type, qualification)?;
    }
    qualify_contract_declarations(
        qualifications,
        id,
        &lowered.value_qualifications,
        &mut lowered.machine.contract,
    )?;
    for block in &mut lowered.machine.blocks {
        for value in block
            .parameters
            .iter_mut()
            .chain(&mut block.erased_scalar_formals)
        {
            qualify_declaration_value(qualifications, id, &lowered.value_qualifications, value)?;
        }
        for operation in &mut block.operations {
            if let terminal_psi::OperationResult::Scalar(value) = &mut operation.result {
                qualify_declaration_value(
                    qualifications,
                    id,
                    &lowered.value_qualifications,
                    value,
                )?;
            }
        }
    }
    let coercions_start = qualifications.catalog.coercions.len();
    qualifications
        .catalog
        .coercions
        .append(&mut lowered.coercions);
    qualifications
        .structural_changes
        .append(&mut lowered.structural_changes);
    qualifications.complete(&lowered.machine, coercions_start)?;
    Ok(())
}
