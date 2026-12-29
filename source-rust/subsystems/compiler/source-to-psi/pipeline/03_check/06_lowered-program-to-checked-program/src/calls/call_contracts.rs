// Resolves the single public contract (`PublicContract`) for every lowered
// invocation, tail call, and boundary call without inspecting callee bodies.

use semantic_vocabulary::{
    CallableContractId, ContractId, InvocationSite, ObligationId, ProofTerm, Proposition,
    ScalarTerm, ScalarType, ValueId,
};
use terminal_check_tables::edges::{Callee, InvocationRow};
use terminal_check_tables::{Checked, Construct, InvocationId, MachineTables, RefusalReason};
use terminal_psi::{
    BoundaryParameterKind, ContractClause, CrashRouteBucket, ErasedProofFormal, MachineContract,
    StructuralArgument, StructuralParameterDeclaration, TerminalMachine, TerminalModule,
    Terminator, ValueDeclaration,
};

#[derive(Clone, Copy)]
pub(crate) struct Inputs<'a> {
    pub callee: Callee,
    pub contract: Option<CallableContractId>,
    pub required_contract: Option<ContractId>,
    pub arguments: &'a [ValueId],
    pub structural_arguments: &'a [StructuralArgument],
    pub erased_arguments: &'a [ScalarTerm],
    pub erased_proof_arguments: &'a [ProofTerm],
    pub requirements: &'a [ObligationId],
    pub claim_transfers: &'a [terminal_psi::ClaimTransfer],
    pub completion_receipts: &'a [terminal_psi::CompletionReceipt],
    pub crash_continuations: Option<&'a [CrashRouteBucket]>,
}

impl<'a> Inputs<'a> {
    /// Resolve the contract declared on this exact descriptor operand.
    pub(crate) fn selected_contract<'module>(
        &self,
        module: &'module TerminalModule,
        tables: &MachineTables,
        callable: ValueId,
    ) -> Result<&'module terminal_psi::TerminalCallableContract, &'static str> {
        if self.required_contract.is_some() {
            return Err("runtime callable carries a declared implementation contract");
        }
        let value = tables
            .values
            .get(callable)
            .ok_or("callable operand has no value declaration")?;
        let ScalarType::Callable(contract) = value.scalar_type else {
            return Err("indirect call operand has no callable contract type");
        };
        if value.rigid.is_some() || self.contract != Some(contract) {
            return Err(
                "internal compiler error: indirect call changed the operand's recorded callable signature",
            );
        }
        module
            .execution
            .callables
            .contract(contract)
            .ok_or("indirect call names no retained callable contract")
    }

    pub(crate) fn declared(
        inputs: terminal_psi::ModuleInvocationInputs<
            'a,
            semantic_vocabulary::TargetMachineCallable,
        >,
    ) -> Self {
        Self {
            callee: Callee::Declared(inputs.callee),
            contract: None,
            required_contract: inputs.required_contract,
            arguments: inputs.arguments,
            structural_arguments: inputs.structural_arguments,
            erased_arguments: inputs.erased_arguments,
            erased_proof_arguments: inputs.erased_proof_arguments,
            requirements: inputs.requirement_obligations,
            claim_transfers: inputs.claim_transfers,
            completion_receipts: inputs.completion_receipts,
            crash_continuations: matches!(
                inputs.callee,
                semantic_vocabulary::TargetMachineCallable::Machine(_)
            )
            .then_some(inputs.crash_continuations),
        }
    }
}

/// Only invocation terminators form calls. A branch has several successor
/// edges, and its edge obligations belong to the ordinary control-flow walk.
pub(crate) fn terminator_site(terminator: &Terminator) -> Option<InvocationSite> {
    match terminator {
        Terminator::InvokeNoNormal { edge, .. } => Some(InvocationSite::InvokeNoNormal(*edge)),
        Terminator::ExternalCompletion { edge, .. } => {
            Some(InvocationSite::ExternalCompletion(*edge))
        }
        Terminator::Jump { .. }
        | Terminator::Conditional { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::EliminateEmpty { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => None,
    }
}

/// Guarantees have the same propositions whether their owner also assigns
/// clause obligations (a checked body) or publishes a boundary declaration.
#[derive(Clone, Copy)]
pub(crate) struct Guarantees<'a> {
    clauses: &'a [ContractClause],
    propositions: &'a [Proposition],
}
impl<'a> Guarantees<'a> {
    #[cfg(any(test, feature = "test-support"))]
    pub fn clause(self, position: usize) -> Option<&'a ContractClause> {
        self.clauses.get(position)
    }
    /// Conservation follows the owned claims at a call. Scalar knowledge keeps
    /// the original clause ordinal for every guarantee it can import.
    pub fn scalar_clauses(self) -> impl Iterator<Item = (usize, &'a Proposition)> {
        self.iter()
            .enumerate()
            .filter(|(_, clause)| !matches!(clause, Proposition::ContentConservation(_)))
    }

    pub fn iter(self) -> impl Iterator<Item = &'a Proposition> {
        self.clauses
            .iter()
            .map(|clause| &clause.proposition)
            .chain(self.propositions)
    }
}

pub(crate) enum ScalarParameters<'a> {
    Values(&'a [ValueDeclaration]),
    Types(&'a [ScalarType]),
}
impl ScalarParameters<'_> {
    pub fn len(&self) -> usize {
        match self {
            Self::Values(values) => values.len(),
            Self::Types(types) => types.len(),
        }
    }
    pub fn scalar_type(&self, position: usize) -> Option<ScalarType> {
        match self {
            Self::Values(values) => values.get(position).map(|value| value.scalar_type),
            Self::Types(types) => types.get(position).copied(),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum ResultFormal {
    Unit,
    Scalar(ValueId),
    Structural(
        semantic_vocabulary::PlaceId,
        semantic_vocabulary::StructuralTypeId,
    ),
}

pub(crate) struct PublicContract<'a> {
    pub requires: &'a [Proposition],
    pub ensures: Guarantees<'a>,
    pub structural_parameters: &'a [StructuralParameterDeclaration],
    pub scalar_parameters: ScalarParameters<'a>,
    pub parameter_order: &'a [BoundaryParameterKind],
    pub result: ResultFormal,
    pub crash_routes: &'a [CrashRouteBucket],
    pub erased_scalar_formals: &'a [ValueDeclaration],
    pub erased_proof_formals: &'a [ErasedProofFormal],
}
impl<'a> PublicContract<'a> {
    fn machine(
        contract: &'a MachineContract,
        structural_parameters: &'a [StructuralParameterDeclaration],
        scalar_parameters: &'a [ValueDeclaration],
        parameter_order: &'a [BoundaryParameterKind],
        result: &'a terminal_psi::TerminalMachineResult,
    ) -> Self {
        Self {
            requires: &contract.requires,
            ensures: Guarantees {
                clauses: &contract.ensures,
                propositions: &[],
            },
            structural_parameters,
            scalar_parameters: ScalarParameters::Values(scalar_parameters),
            parameter_order,
            result: match result {
                terminal_psi::TerminalMachineResult::Unit => ResultFormal::Unit,
                terminal_psi::TerminalMachineResult::Scalar(value) => {
                    ResultFormal::Scalar(value.id)
                }
                terminal_psi::TerminalMachineResult::Structural(result) => {
                    ResultFormal::Structural(result.place, result.structural_type)
                }
            },
            crash_routes: &contract.crash_routes,
            erased_scalar_formals: &contract.erased_scalar_formals,
            erased_proof_formals: &contract.erased_proof_formals,
        }
    }
}

pub(crate) struct Invocation<'a> {
    pub inputs: Inputs<'a>,
    pub contract: PublicContract<'a>,
}

impl<'a> Invocation<'a> {
    pub(crate) fn structural_inputs(
        &self,
    ) -> (
        &'a [StructuralParameterDeclaration],
        Option<semantic_vocabulary::MachineId>,
    ) {
        // Dependent extents belong to the machine that supplied the public
        // header. A descriptor or separate selected requirement supplies its
        // own contract; the implementation's inputs cannot justify its shape.
        let owner = match (self.inputs.callee, self.inputs.required_contract) {
            (Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(id)), None) => {
                Some(id)
            }
            _ => None,
        };
        (self.contract.structural_parameters, owner)
    }
}

/// A frame-reusing jump keeps both actual lanes and its complete callable
/// interface. Arrival and loan checking still judge the transfer itself.
pub(crate) struct TailCall<'a> {
    pub callee: &'a TerminalMachine,
    pub block: &'a terminal_psi::Block,
    pub arguments: &'a [ValueId],
    pub structural_arguments: &'a [StructuralArgument],
}

/// Borrow only actual blocks and jump edges, prepared once for this caller.
/// Header matching then visits neither the whole body nor an ID-sized table.
pub(crate) struct TailCallSites<'a> {
    caller: &'a TerminalMachine,
    blocks_dense: bool, // True when `blocks[i].id == i + 1`, enabling O(1) direct indexing.
    sorted_blocks: Option<Vec<&'a terminal_psi::Block>>, // Populated only when `caller.blocks` is not strictly ordered by id.
    jumps: Vec<(semantic_vocabulary::EdgeId, &'a terminal_psi::Block)>, // Sorted by `EdgeId` for binary search.
}

impl<'a> TailCallSites<'a> {
    pub(crate) fn new(caller: &'a TerminalMachine) -> Self {
        let mut jumps = Vec::new();
        let mut blocks_strictly_ordered = true;
        let mut blocks_dense = true;
        let mut previous_block_id = None;
        for (block_index, block) in caller.blocks.iter().enumerate() {
            if let Some(previous_id) = previous_block_id
                && previous_id >= block.id
            {
                blocks_strictly_ordered = false;
            }
            if block.id.get() as usize != block_index + 1 {
                blocks_dense = false;
            }
            previous_block_id = Some(block.id);
            if let Terminator::Jump { edge, .. } = &block.terminator {
                jumps.push((*edge, block));
            }
        }
        let sorted_blocks = if blocks_strictly_ordered {
            None
        } else {
            let mut blocks: Vec<&'a terminal_psi::Block> = caller.blocks.iter().collect();
            blocks.sort_unstable_by_key(|block| block.id);
            Some(blocks)
        };
        if jumps.len() > 1 && !jumps.is_sorted_by_key(|(edge, _)| *edge) {
            jumps.sort_unstable_by_key(|(edge, _)| *edge);
        }
        Self {
            caller,
            blocks_dense: blocks_strictly_ordered && blocks_dense,
            sorted_blocks,
            jumps,
        }
    }

    fn unique_block(
        &self,
        target: semantic_vocabulary::BlockId,
    ) -> Option<&'a terminal_psi::Block> {
        if self.blocks_dense {
            let slot = usize::try_from(target.get() - 1).ok()?;
            return self.caller.blocks.get(slot);
        }
        if let Some(blocks) = &self.sorted_blocks {
            let position = blocks.partition_point(|block| block.id < target);
            let head = blocks.get(position).copied()?;
            if head.id != target
                || blocks
                    .get(position + 1)
                    .is_some_and(|next| next.id == target)
            {
                return None;
            }
            Some(head)
        } else {
            let position = self
                .caller
                .blocks
                .binary_search_by_key(&target, |block| block.id)
                .ok()?;
            self.caller.blocks.get(position)
        }
    }
}

pub(crate) fn tail_call<'a>(
    module: &'a TerminalModule,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
    sites: &TailCallSites<'a>,
    callee: semantic_vocabulary::MachineId,
    edge: semantic_vocabulary::EdgeId,
) -> Checked<TailCall<'a>> {
    let caller = sites.caller;
    let malformed = |detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            caller.id,
            Construct::Edge(edge),
            detail,
        )
    };
    let callee = module
        .machine(callee)
        .ok_or_else(|| malformed("tail call names an unavailable machine"))?;
    let position = sites.jumps.partition_point(|(actual, _)| *actual < edge);
    let Some((actual, block)) = sites.jumps.get(position) else {
        return Err(malformed("tail interface names no unique actual jump"));
    };
    if *actual != edge
        || sites
            .jumps
            .get(position + 1)
            .is_some_and(|(next, _)| *next == edge)
    {
        return Err(malformed("tail interface names no unique actual jump"));
    }
    let block = *block;
    let Terminator::Jump {
        target,
        arguments,
        structural_arguments: structural,
        erased_arguments: erased,
        erased_proof_arguments: proofs,
        ..
    } = &block.terminator
    else {
        return Err(malformed("tail interface names no unique actual jump"));
    };
    let Some(head) = sites.unique_block(*target) else {
        return Err(malformed("tail call names no unique loop head"));
    };
    // A head may use different value/place IDs, while retaining the exact
    // scalar types and structural access, multiplicity and qualifications.
    if !proofs.is_empty()
        || head.erased_scalar_formals.len() != erased.len()
        || head.erased_scalar_formals.len() != callee.erased_scalar_formals.len()
        || head
            .erased_scalar_formals
            .iter()
            .zip(&callee.erased_scalar_formals)
            .any(|(actual, formal)| actual.value_type() != formal.value_type())
        || head.parameters.len() != arguments.len()
        || head.parameters.len() != callee.parameters.len()
        || head
            .parameters
            .iter()
            .zip(&callee.parameters)
            .any(|(actual, formal)| actual.value_type() != formal.value_type())
        || head.structural_parameters.len() != structural.len()
        || head.structural_parameters.len() != callee.structural_parameters.len()
        || head
            .structural_parameters
            .iter()
            .zip(&callee.structural_parameters)
            .any(|(actual, formal)| {
                let nominal_matches = actual.structural_type != formal.structural_type
                    && nominal_calls
                        .binary_search_by_key(
                            &(
                                caller.id,
                                terminal_psi::CallSite::Edge(edge),
                                terminal_psi::generic_calls::CallTypePosition::Parameter(
                                    actual.position,
                                ),
                            ),
                            |row| row.key(),
                        )
                        .ok()
                        .is_some_and(|index| {
                            let row = &nominal_calls[index];
                            row.callee == callee.id
                                && row.expected == formal.structural_type
                                && (row.actual == actual.structural_type
                                    || terminal_semantics::descriptor_reborrow_matches(
                                        module.types.structural_types.iter(),
                                        row.actual,
                                        actual.access,
                                        Some(actual.access),
                                        actual.structural_type,
                                        actual.access,
                                    ))
                                && terminal_semantics::calls::nominal_call_type_matches(
                                    module, caller, callee, arguments, row,
                                )
                        });
                // A const-generic extent names its owning machine's own
                // parameter, so the head and the callee spell `[T; Count]`
                // with different identities. The jump's scalar actuals
                // supply the substitution between them.
                let extent_matches = actual.structural_type != formal.structural_type
                    && terminal_semantics::calls::const_array_argument_matches(
                        module,
                        caller,
                        callee,
                        arguments,
                        actual.structural_type,
                        formal.structural_type,
                    );
                actual.position != formal.position
                    || (actual.structural_type != formal.structural_type
                        && !nominal_matches
                        && !extent_matches)
                    || actual.multiplicity != formal.multiplicity
                    || actual.access != formal.access
                    || actual.qualifications != formal.qualifications
                    || actual.projected_qualifications != formal.projected_qualifications
                    || actual.additional_input_qualifications
                        != formal.additional_input_qualifications
            })
    {
        return Err(malformed(
            "tail call's loop head does not carry its callable's formals",
        ));
    }
    callee
        .contract
        .validate_parameter_order()
        .map_err(malformed)?;
    Ok(TailCall {
        callee,
        block,
        arguments,
        structural_arguments: structural,
    })
}

/// The actual evaluated operands of either a declared or selected call.
pub(crate) fn operation_inputs(operation: &terminal_psi::Operation) -> Option<Inputs<'_>> {
    if let Some(inputs) = operation.declared_invocation() {
        return Some(Inputs::declared(inputs));
    }
    operation.kind.callable_invocation().map(|inputs| Inputs {
        callee: Callee::Selected {
            callable: inputs.callee,
        },
        contract: Some(inputs.contract),
        required_contract: operation.required_contract,
        arguments: inputs.arguments,
        structural_arguments: inputs.structural_arguments,
        erased_arguments: inputs.erased_arguments,
        erased_proof_arguments: inputs.erased_proof_arguments,
        requirements: inputs.requirement_obligations,
        claim_transfers: inputs.claim_transfers,
        completion_receipts: &[],
        crash_continuations: Some(inputs.crash_continuations),
    })
}

/// Enumerate each executable call at its actual site, including runtime callables
/// and owned cleanup actions.
fn lowered_calls(machine: &TerminalMachine) -> impl Iterator<Item = (InvocationSite, Inputs<'_>)> {
    machine.blocks.iter().flat_map(|block| {
        block.operations.iter().filter_map(|operation| {
            Some((InvocationSite::Operation(operation.id), operation_inputs(operation)?))
        }).chain(block.terminator.declared_invocation().map(|(site, inputs)| (site, Inputs::declared(inputs))))
        .chain(block.terminator.cleanup_rosters().flat_map(|(edge, actions)| {
            actions.iter().enumerate().filter_map(move |(ordinal, action)| {
                let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action else { return None };
                Some((InvocationSite::Cleanup { edge, action_ordinal: u32::try_from(ordinal).ok()? },
                    Inputs::declared(crate::owned_cleanup::inputs(cleanup))))
            })
        }))
    })
}

/// Join the canonical calls with their table identities once for a machine walk.
/// A missing or repeated occurrence on either side cannot supply a contract.
pub(crate) struct MachineCalls<'a> {
    sites: Vec<(InvocationSite, InvocationId, Inputs<'a>)>, // Sorted by `InvocationSite`; 1:1 with `tables.invocations`.
}

impl<'a> MachineCalls<'a> {
    pub(crate) fn new(caller: &'a TerminalMachine, tables: &MachineTables) -> Checked<Self> {
        let foreign = |detail| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                caller.id,
                Construct::Machine,
                detail,
            )
        };
        let mut lowered_iter = lowered_calls(caller);
        let Some(first_lowered) = lowered_iter.next() else {
            if tables.invocations.is_empty() {
                return Ok(Self { sites: Vec::new() });
            }
            return Err(foreign("a call does not have exactly one invocation row"));
        };
        let mut rows = Vec::with_capacity(tables.invocations.len());
        rows.extend(tables.invocations.iter().map(|(id, row)| (row.site, id)));
        let placeholder_id = rows
            .first()
            .map(|&(_, id)| id)
            .ok_or_else(|| foreign("a call does not have exactly one invocation row"))?;
        let mut sites = Vec::with_capacity(rows.len());
        sites.push((first_lowered.0, placeholder_id, first_lowered.1));
        sites.extend(lowered_iter.map(|(site, inputs)| (site, placeholder_id, inputs)));
        if !sites.is_sorted_by_key(|(site, _, _)| *site) {
            sites.sort_unstable_by_key(|(site, _, _)| *site);
        }
        if sites.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(foreign(
                "internal compiler error: call site has multiple call targets",
            ));
        }
        if !rows.is_sorted() {
            rows.sort_unstable();
        }
        if sites.len() != rows.len() {
            return Err(foreign("a call does not have exactly one invocation row"));
        }
        for (slot, (row_site, id)) in sites.iter_mut().zip(rows) {
            if slot.0 != row_site {
                return Err(foreign("a call does not have exactly one invocation row"));
            }
            slot.1 = id;
        }
        Ok(Self { sites })
    }

    pub(crate) fn get(&self, site: InvocationSite) -> Option<(InvocationId, Inputs<'a>)> {
        let site_index = self
            .sites
            .binary_search_by_key(&site, |entry| entry.0)
            .ok()?;
        Some((self.sites[site_index].1, self.sites[site_index].2))
    }

    pub(crate) fn invocation(
        &self,
        module: &'a TerminalModule,
        caller: &'a TerminalMachine,
        tables: &MachineTables,
        row: &InvocationRow,
    ) -> Checked<Invocation<'a>> {
        let (id, inputs) = self.get(row.site).ok_or_else(|| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                caller.id,
                Construct::Machine,
                "invocation row restates no lowered call",
            )
        })?;
        invocation_with_inputs(module, caller, tables, id, row, inputs)
    }
}

/// A checked provider boundary may forward memberships that already appear on
/// an owned or shared structural parameter of the same carrier type, or return
/// unconditional structural memberships whose provenance is either authorized
/// on this boundary directly or gated by `requires_checked_result` so only a
/// checked provider candidate (proved in `static_contracts/static_contracts.rs`)
/// may supply it.
fn provider_forwards_result_memberships(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    result: &terminal_psi::BoundaryStructuralResultDeclaration,
) -> bool {
    let is_provider = boundary.declaration.as_ref().is_some_and(|declaration| {
        declaration.execution == terminal_psi::CheckedBoundaryExecution::Provider
    });
    if !is_provider {
        return false;
    }
    let checked_result = boundary.requires_checked_result(
        &module.types.structural_domains,
        &module.types.scalar_qualifications.domains,
    );
    let authorizes = |domain: &terminal_psi::StructuralDomainDeclaration| {
        domain.authorizes_boundary_requirement(
            boundary.identity,
            boundary
                .declaration
                .as_ref()
                .map(|callable| &callable.source.state),
        ) || boundary
            .declaration
            .as_ref()
            .and_then(|callable| callable.source.specialization.as_ref())
            .is_some_and(|spec| {
                domain.establishment_routes.as_ref().is_some_and(|routes| {
                    routes.iter().any(|route| {
                        matches!(
                            route,
                            terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
                                requirement_identity,
                                ..
                            } if *requirement_identity == spec.template_callable
                        )
                    })
                })
            })
    };
    let projected_tip_carrier =
        |path: &[terminal_psi::StructuralPathSegment]| -> Option<semantic_vocabulary::StructuralTypeId> {
            let mut current = result.structural_type;
            let mut active_case: Option<semantic_vocabulary::StructuralCaseId> = None;
            for step in path {
                let decl = module.structural_type(current)?;
                match step {
                    terminal_psi::StructuralPathSegment::Case(case_id) => {
                        if !decl.shape.cases().iter().any(|case| case.id == *case_id) {
                            return None;
                        }
                        active_case = Some(*case_id);
                    }
                    terminal_psi::StructuralPathSegment::Field(field_identity) => {
                        let fields = match active_case {
                            Some(case_id) => decl
                                .shape
                                .cases()
                                .iter()
                                .find(|case| case.id == case_id)
                                .map(|case| case.fields.as_slice()),
                            None => decl.shape.direct_fields(),
                        }?;
                        let field = fields.iter().find(|field| field.identity == *field_identity)?;
                        current = field.field_type.as_structural()?;
                        active_case = None;
                    }
                    terminal_psi::StructuralPathSegment::Referent => {
                        if active_case.is_some() {
                            return None;
                        }
                        let terminal_psi::StructuralTypeShape::Reference { referent, .. } =
                            &decl.shape
                        else {
                            return None;
                        };
                        current = *referent;
                    }
                    terminal_psi::StructuralPathSegment::AllElements
                    | terminal_psi::StructuralPathSegment::FixedIndex(_)
                    | terminal_psi::StructuralPathSegment::FixedRange { .. }
                    | terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
                    | terminal_psi::StructuralPathSegment::RepresentationView { .. } => {
                        return None;
                    }
                }
            }
            Some(current)
        };
    let is_unconditional =
        |domain: &terminal_psi::StructuralDomainDeclaration,
         expected_carrier: semantic_vocabulary::StructuralTypeId| {
            domain.carrier == expected_carrier
                && domain.complete_predicate_theory
                && domain
                    .predicate
                    .as_ref()
                    .is_some_and(|predicate| predicate.proposition == Proposition::Truth)
                && domain.byte_predicate.is_none()
        };
    let root_ok = result.qualifications.iter().all(|id| {
        let Some(domain) = module.structural_domain(*id) else {
            return false;
        };
        if domain.carrier != result.structural_type {
            return false;
        }
        let forwarded = boundary.structural_parameters.iter().any(|formal| {
            matches!(
                formal.access,
                terminal_psi::StructuralAccess::Owned
                    | terminal_psi::StructuralAccess::SharedBorrow
            ) && formal.structural_type == result.structural_type
                && formal.qualifications.contains(id)
        });
        if forwarded {
            return true;
        }
        let prerequisites = domain.missing_membership_requirements(
            &module.types.structural_domains,
            &result.qualifications,
        );
        if is_unconditional(domain, result.structural_type)
            && authorizes(domain)
            && prerequisites.is_some_and(|missing| missing.is_empty())
        {
            return true;
        }
        checked_result
            && domain
                .required_domain_closure(&module.types.structural_domains)
                .is_some_and(|closure| {
                    closure.into_iter().all(|row| {
                        is_unconditional(row, result.structural_type)
                            && row.content_projection.is_none()
                    })
                })
    });
    if !root_ok {
        return false;
    }
    result.projected_qualifications.iter().all(|projected| {
        let Some(domain) = module.structural_domain(projected.domain) else {
            return false;
        };
        let Some(tip_carrier) = projected_tip_carrier(&projected.path) else {
            return false;
        };
        if domain.carrier != tip_carrier {
            return false;
        }
        let same_path_domains: Vec<semantic_vocabulary::StructuralDomainId> = result
            .projected_qualifications
            .iter()
            .filter(|other| other.path == projected.path)
            .map(|other| other.domain)
            .collect();
        let prerequisites = domain
            .missing_membership_requirements(&module.types.structural_domains, &same_path_domains);
        if is_unconditional(domain, tip_carrier)
            && authorizes(domain)
            && prerequisites.is_some_and(|missing| missing.is_empty())
        {
            return true;
        }
        let forwarded = boundary.structural_parameters.iter().any(|formal| {
            matches!(
                formal.access,
                terminal_psi::StructuralAccess::Owned
                    | terminal_psi::StructuralAccess::SharedBorrow
            ) && (formal.qualifications.contains(&projected.domain)
                || formal
                    .projected_qualifications
                    .iter()
                    .any(|projected_item| projected_item.domain == projected.domain))
        });
        if forwarded {
            return true;
        }
        checked_result
            && domain
                .required_domain_closure(&module.types.structural_domains)
                .is_some_and(|closure| {
                    closure.into_iter().all(|row| {
                        is_unconditional(row, tip_carrier) && row.content_projection.is_none()
                    })
                })
    })
}

fn core_resident_returns_memberships(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    result: &terminal_psi::BoundaryStructuralResultDeclaration,
) -> bool {
    let Some(callable) = &boundary.declaration else {
        return false;
    };
    let terminal_psi::CheckedBoundaryExecution::CoreResident(resident_op) = callable.execution
    else {
        return false;
    };
    let allow_contract_predicate = match resident_op {
        language_core::sealed_intrinsics::CoreResidentOperation::Initialize
        | language_core::sealed_intrinsics::CoreResidentOperation::InitializePinned
        | language_core::sealed_intrinsics::CoreResidentOperation::BorrowPinnedMut => false,
        language_core::sealed_intrinsics::CoreResidentOperation::AdoptZeroed
        | language_core::sealed_intrinsics::CoreResidentOperation::ZeroInitialize
        | language_core::sealed_intrinsics::CoreResidentOperation::RetirePlain => true,
        language_core::sealed_intrinsics::CoreResidentOperation::MoveOut
        | language_core::sealed_intrinsics::CoreResidentOperation::DestroyTake
        | language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
        | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
        | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
        | language_core::sealed_intrinsics::CoreResidentOperation::StackBackingOpen
        | language_core::sealed_intrinsics::CoreResidentOperation::StackBackingClose
        | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice
        | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut
        | language_core::sealed_intrinsics::CoreResidentOperation::Relocate => return false,
    };
    let declaration = &callable.source;
    let (issuer, identity) = declaration.specialization.as_ref().map_or(
        (declaration.semantic_declaration, declaration.callable),
        |applied| {
            (
                applied.template_semantic_declaration,
                applied.template_callable,
            )
        },
    );
    result.qualifications.iter().all(|id| {
        let Some(domain) = module.structural_domain(*id) else {
            return false;
        };
        if domain.carrier != result.structural_type || domain.byte_predicate.is_some() {
            return false;
        }
        let predicate_ok = allow_contract_predicate
            || (domain.complete_predicate_theory
                && domain
                    .predicate
                    .as_ref()
                    .is_some_and(|predicate| predicate.proposition == Proposition::Truth));
        let prerequisites = domain.missing_membership_requirements(
            &module.types.structural_domains,
            &result.qualifications,
        );
        let authorized = domain.establishment_routes.as_ref().is_some_and(|routes| {
            routes.iter().any(|route| match route {
                terminal_psi::StructuralEstablishmentRoute::ExactMachine {
                    declaration,
                    machine_identity,
                } => {
                    (declaration.identity() == issuer && *machine_identity == identity)
                        || (declaration.identity() == issuer
                            && *machine_identity == boundary.identity)
                }
                terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
                    requirement_identity,
                    ..
                } => {
                    *requirement_identity == identity || *requirement_identity == boundary.identity
                }
                terminal_psi::StructuralEstablishmentRoute::CheckedRequirement { .. } => false,
            })
        });
        predicate_ok && authorized && prerequisites.is_some_and(|missing| missing.is_empty())
    })
}

fn core_each_returns_memberships(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    result: &terminal_psi::BoundaryStructuralResultDeclaration,
) -> bool {
    let Some(callable) = &boundary.declaration else {
        return false;
    };
    let terminal_psi::CheckedBoundaryExecution::CoreEach(each_op) = callable.execution else {
        return false;
    };
    use language_core::sealed_intrinsics::CoreEachOperation as Op;
    match each_op {
        Op::IntoOneQuantity
        | Op::IntoOne
        | Op::BorrowOne
        | Op::BorrowOneMut
        | Op::SparseBorrowOne
        | Op::SparseBorrowOneMut => {
            // Extracting or borrowing an obligation from an established `Each* in Custody`
            // transfers the qualifications already established before `from_one*`; Stage 05
            // verifies that `ElementObligation` matches `BaseObligation` identically.
            let [each_param] = boundary.structural_parameters.as_slice() else {
                return false;
            };
            let referent = module
                .structural_type(result.structural_type)
                .and_then(|ty| match &ty.shape {
                    terminal_psi::StructuralTypeShape::Reference { referent, .. } => {
                        Some(*referent)
                    }
                    terminal_psi::StructuralTypeShape::Opaque
                    | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                    | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                    | terminal_psi::StructuralTypeShape::ByteSequence(_)
                    | terminal_psi::StructuralTypeShape::ElementView { .. }
                    | terminal_psi::StructuralTypeShape::Record { .. }
                    | terminal_psi::StructuralTypeShape::FixedArray { .. }
                    | terminal_psi::StructuralTypeShape::Sum { .. }
                    | terminal_psi::StructuralTypeShape::Mixed { .. }
                    | terminal_psi::StructuralTypeShape::TargetSum { .. }
                    | terminal_psi::StructuralTypeShape::AtomicCell(_)
                    | terminal_psi::StructuralTypeShape::TypeParameter => None,
                });
            !each_param.qualifications.is_empty()
                && result.qualifications.iter().all(|id| {
                    module.structural_domain(*id).is_some_and(|domain| {
                        domain.carrier == result.structural_type || referent == Some(domain.carrier)
                    })
                })
        }
        Op::EmptyQuantity
        | Op::FromOneQuantity
        | Op::MergeQuantity
        | Op::Empty
        | Op::FromOne
        | Op::Merge
        | Op::ShiftLeft
        | Op::ShiftRight
        | Op::SparseEmpty
        | Op::SparseFromOne
        | Op::SparseFromRange
        | Op::SparseIntoRange
        | Op::SparseMerge => {
            let declaration = &callable.source;
            let (issuer, identity) = declaration.specialization.as_ref().map_or(
                (declaration.semantic_declaration, declaration.callable),
                |applied| {
                    (
                        applied.template_semantic_declaration,
                        applied.template_callable,
                    )
                },
            );
            result.qualifications.iter().all(|id| {
                let Some(domain) = module.structural_domain(*id) else {
                    return false;
                };
                if domain.carrier != result.structural_type || domain.byte_predicate.is_some() {
                    return false;
                }
                let prerequisites = domain.missing_membership_requirements(
                    &module.types.structural_domains,
                    &result.qualifications,
                );
                let authorized = domain.establishment_routes.as_ref().is_some_and(|routes| {
                    routes.iter().any(|route| match route {
                        terminal_psi::StructuralEstablishmentRoute::ExactMachine {
                            declaration,
                            machine_identity,
                        } => {
                            (declaration.identity() == issuer && *machine_identity == identity)
                                || (declaration.identity() == issuer
                                    && *machine_identity == boundary.identity)
                        }
                        terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
                            requirement_identity,
                            ..
                        } => {
                            *requirement_identity == identity
                                || *requirement_identity == boundary.identity
                        }
                        terminal_psi::StructuralEstablishmentRoute::CheckedRequirement {
                            ..
                        } => false,
                    })
                });
                authorized && prerequisites.is_some_and(|missing| missing.is_empty())
            })
        }
        Op::RetireEmptyQuantity
        | Op::SplitQuantity
        | Op::RetireEmpty
        | Op::Split
        | Op::SparseRetireEmpty
        | Op::SparseSplitOne => false,
    }
}

pub(crate) fn invocation<'a>(
    module: &'a TerminalModule,
    caller: &'a TerminalMachine,
    tables: &MachineTables,
    id: InvocationId,
    row: &InvocationRow,
) -> Checked<Invocation<'a>> {
    let mut candidates = lowered_calls(caller).filter(|(site, _)| *site == row.site);
    let refuse = |detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            caller.id,
            Construct::Invocation(id),
            detail,
        )
    };
    let (_, inputs) = candidates
        .next()
        .ok_or_else(|| refuse("invocation row restates no lowered call"))?;
    if candidates.next().is_some() {
        return Err(refuse(
            "internal compiler error: call site has multiple call targets",
        ));
    }
    invocation_with_inputs(module, caller, tables, id, row, inputs)
}

pub(crate) fn invocation_with_inputs<'a>(
    module: &'a TerminalModule,
    caller: &'a TerminalMachine,
    tables: &MachineTables,
    id: InvocationId,
    row: &InvocationRow,
    inputs: Inputs<'a>,
) -> Checked<Invocation<'a>> {
    let concerns = Construct::Invocation(id);
    let refuse =
        |detail| crate::refusal(RefusalReason::ForeignIdentity, caller.id, concerns, detail);
    if row.callee != inputs.callee || row.required_contract != inputs.required_contract {
        return Err(refuse(
            "internal compiler error: call site and call instruction name different targets",
        ));
    }
    let contract = match inputs.callee {
        Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(id)) => {
            let contract = module
                .invocation_machine_contract(id, inputs.required_contract)
                .ok_or_else(|| refuse("call has no exact published contract"))?;
            PublicContract::machine(
                contract,
                &contract.structural_parameters,
                &contract.parameters,
                &contract.parameter_order,
                &contract.result,
            )
        }
        Callee::Selected { callable } => {
            let contract = inputs
                .selected_contract(module, tables, callable)
                .map_err(refuse)?;
            PublicContract::machine(
                &contract.proof,
                &contract.structural_parameters,
                &contract.scalar_parameters,
                &contract.parameter_order,
                &contract.proof_result,
            )
        }
        Callee::Declared(semantic_vocabulary::TargetMachineCallable::Boundary(boundary)) => {
            if inputs.required_contract.is_some() {
                return Err(refuse(
                    "boundary call carries a selected implementation contract",
                ));
            }
            let boundary = module.boundary_machine(boundary).ok_or_else(|| {
                refuse(
                    "internal compiler error: boundary call does not name an exported declaration",
                )
            })?;
            if (boundary.declaration.is_none()
                && !crate::is_generated_accessor_boundary(module, boundary.id))
                || boundary.role != terminal_psi::BoundaryDeclarationRole::Callable
            {
                return Err(refuse("boundary has no exact callable declaration"));
            }
            // External completion transfers control permanently. Its exact
            // declaration and occurrence must agree before any caller reads
            // the published contract.
            match (boundary.completion, row.site) {
                (
                    semantic_vocabulary::BoundaryCompletion::NormalReturn,
                    InvocationSite::Operation(_),
                ) => {}
                (
                    semantic_vocabulary::BoundaryCompletion::External(_),
                    InvocationSite::ExternalCompletion(_),
                ) => {
                    if !boundary.crash_routes.is_empty() {
                        return Err(crate::refusal(
                            RefusalReason::Violation,
                            caller.id,
                            concerns,
                            "external completion that declares a crash route",
                        ));
                    }
                }
                _ => {
                    return Err(refuse(
                        "boundary call site does not match its declaration's completion",
                    ));
                }
            }
            // Blocking retains the ordinary stack and loan window. The exact
            // published envelope is still required; suspension needs a separate
            // continuation/carry producer, checked with all call forms below.
            let envelope =
                crate::boundary_envelope_or_generated(module, boundary.id).ok_or_else(|| {
                    refuse(
                        "internal compiler error: boundary is missing a complete effect signature",
                    )
                })?;
            if boundary.declaration.as_ref().is_some_and(|declaration| {
                declaration.source.published_may_suspend != envelope.suspends
                    || declaration.source.published_may_block != envelope.blocks
            }) {
                return Err(refuse(
                    "internal compiler error: exported operational contract differs from its declared or inferred signature",
                ));
            }
            // A formal's own domains are its type, judged with every call's
            // structural arguments. Additional provider obligations still
            // need their independent proof and publication.
            // Call formation checks projected result domains at each field path.
            // Provider admission requires those same field/domain pairs.
            // Formation checks scalar input domains against exact actual
            // types; scalar requires remain ordinary call obligations below.
            if boundary
                .structural_parameters
                .iter()
                .any(|formal| !formal.additional_input_qualifications.is_empty())
                || matches!(&boundary.result, terminal_psi::BoundaryMachineResult::Structural(result)
                if !result.qualifications.is_empty()
                    && !core_resident_returns_memberships(module, boundary, result)
                    && !core_each_returns_memberships(module, boundary, result)
                    && !provider_forwards_result_memberships(module, boundary, result))
            {
                return Err(crate::refusal(
                    RefusalReason::Unsupported,
                    caller.id,
                    concerns,
                    "boundary call needs its structural qualification proof",
                ));
            }
            if !boundary.content_guarantees.is_empty() {
                let InvocationSite::Operation(producer) = row.site else {
                    return Err(refuse(
                        "content call needs an exact normal producer operation",
                    ));
                };
                let operation = caller
                    .operation(producer)
                    .ok_or_else(|| refuse("content call producer is absent"))?;
                let requested =
                    terminal_semantics::content_transformations::boundary_calls::compositions(
                        module, caller, operation,
                    )
                    .map_err(refuse)?;
                let published = &caller.content_partition_compositions;
                let first = published.partition_point(|row| row.producer_operation < producer);
                let rows = published[first..]
                    .iter()
                    .take_while(|row| row.producer_operation == producer);
                if rows.ne(&requested) {
                    return Err(refuse(
                        "content call has no exact normal completion composition",
                    ));
                }
            }
            // The descriptor checker verifies writable reference fields and
            // applies their published lifetime anchors at each call.
            for qualification in &boundary.normal_qualifications {
                if !module
                    .types
                    .structural_domains
                    .iter()
                    .any(|decl| decl.id == qualification.domain)
                {
                    return Err(refuse(
                        "boundary normal qualification names no declared structural domain",
                    ));
                }
            }
            if !terminal_semantics::structural_qualifications::formal_domains_cover_requirements(
                &boundary.structural_parameters,
                &boundary.requires,
            ) {
                return Err(crate::refusal(
                    RefusalReason::Unsupported,
                    caller.id,
                    concerns,
                    "boundary contract needs structural domain, reference or content publication",
                ));
            }
            PublicContract {
                requires: &boundary.scalar_requires,
                ensures: Guarantees {
                    clauses: &[],
                    propositions: &boundary.scalar_ensures,
                },
                structural_parameters: &boundary.structural_parameters,
                scalar_parameters: ScalarParameters::Types(&boundary.scalar_parameters),
                parameter_order: &boundary.parameter_order,
                result: match &boundary.result {
                    terminal_psi::BoundaryMachineResult::Unit => ResultFormal::Unit,
                    terminal_psi::BoundaryMachineResult::Scalar(_) => {
                        let result = boundary.scalar_contract_result().ok_or_else(|| {
                            refuse("internal compiler error: boundary scalar result is missing its contract ID")
                        })?;
                        ResultFormal::Scalar(result.id)
                    }
                    terminal_psi::BoundaryMachineResult::Structural(_) => {
                        let (place, value_type) =
                            boundary.structural_contract_result().ok_or_else(|| {
                                refuse("internal compiler error: boundary composite result is missing its contract ID")
                            })?;
                        ResultFormal::Structural(place, value_type)
                    }
                },
                crash_routes: &boundary.crash_routes,
                erased_scalar_formals: &[],
                erased_proof_formals: &[],
            }
        }
    };
    Ok(Invocation { inputs, contract })
}

#[cfg(test)]
mod tests {
    use super::provider_forwards_result_memberships;
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, DomainSemanticId,
        MachineId, PlaceId, StructuralDomainId, StructuralFieldId, StructuralTypeId,
    };
    use std::sync::Arc;
    use terminal_psi::{
        BindingRelevance, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryStructuralResultDeclaration, CheckedBoundaryCallable,
        CheckedBoundaryExecution, CheckedMachineDeclaration, NominalDeclarationIdentity,
        StructuralAccess, StructuralDomainDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralParameterDeclaration,
        StructuralPathQualification, StructuralPathSegment, StructuralRecordStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex, TerminalModule,
    };

    #[test]
    fn provider_forwards_result_memberships_follows_referent_projections() {
        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        let mut identities = module.identities.into_builder();
        let lock_type = StructuralTypeId::new(1).unwrap();
        let lock_ref_type = StructuralTypeId::new(2).unwrap();
        let guard_type = StructuralTypeId::new(3).unwrap();
        let lock_domain = StructuralDomainId::new(1).unwrap();
        let guard_domain = StructuralDomainId::new(2).unwrap();
        let lock_field = identities.intern("lock");
        let lock_name = identities.intern("Lock");
        let lock_ref_name = identities.intern("@Lock");
        let guard_name = identities.intern("Guard");
        let lock_domain_name = identities.intern("Lock::Initialized");
        let guard_domain_name = identities.intern("Guard::Held");
        module.identities = identities.build();

        module.types.structural_types = vec![
            StructuralTypeDeclaration {
                id: lock_type,
                identity: lock_name,
                declaration_identity: lock_name,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                id: lock_ref_type,
                identity: lock_ref_name,
                declaration_identity: lock_ref_name,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: lock_type,
                    access: StructuralAccess::SharedBorrow,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                id: guard_type,
                identity: guard_name,
                declaration_identity: guard_name,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Linear,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: lock_field,
                        inline_carrier: None,
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: lock_field,
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Structural(lock_ref_type),
                        storage: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        let make_domain = |id: StructuralDomainId,
                           carrier: StructuralTypeId,
                           identity: TerminalIdentityIndex,
                           subject: TerminalIdentityIndex| {
            StructuralDomainDeclaration {
                required_memberships: None,
                complete_predicate_theory: false,
                predicate: None,
                id,
                semantic_domain: DomainSemanticId::new(id.get()).unwrap(),
                identity,
                carrier,
                subject_identity: subject,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
            }
        };
        module.types.structural_domains = vec![
            make_domain(lock_domain, lock_type, lock_domain_name, lock_name),
            make_domain(guard_domain, guard_type, guard_domain_name, guard_name),
        ];

        let identity = TerminalIdentityIndex::ABSENT;
        let result = BoundaryStructuralResultDeclaration {
            structural_type: guard_type,
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: Vec::new(),
            projected_qualifications: vec![StructuralPathQualification {
                path: Arc::from([
                    StructuralPathSegment::Field(lock_field),
                    StructuralPathSegment::Referent,
                ]),
                domain: lock_domain,
            }],
        };
        let boundary = BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(1).unwrap(),
            declaration: Some(CheckedBoundaryCallable {
                service_declaration: [1; 32],
                source: CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: NominalDeclarationIdentity::new(identity),
                    state: NominalDeclarationIdentity::new(identity),
                    semantic_declaration: identity,
                    parameter_types: Vec::new(),
                    callable: identity,
                    result_type: identity,
                    contract: [2; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
                execution: CheckedBoundaryExecution::Provider,
                method_arguments: Vec::new(),
                operational_dependencies: None,
            }),
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity,
            owner: NominalDeclarationIdentity::new(identity),
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: vec![StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: lock_type,
                access: StructuralAccess::SharedBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: vec![lock_domain].into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            }],
            result: BoundaryMachineResult::Structural(result.clone()),
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        };

        // Positive: `Field(lock) -> Referent` resolves to `Lock`, and `lock_domain` is forwarded.
        assert!(provider_forwards_result_memberships(
            &module, &boundary, &result,
        ));

        // Negative: missing formal qualification on the lock parameter fails closed.
        let mut missing_formal = boundary.clone();
        missing_formal.structural_parameters[0]
            .qualifications
            .clear();
        assert!(!provider_forwards_result_memberships(
            &module,
            &missing_formal,
            &result,
        ));

        // Negative: applying `Referent` to a non-reference carrier fails closed.
        let mut non_ref_result = result.clone();
        non_ref_result.projected_qualifications[0].path =
            Arc::from([StructuralPathSegment::Referent]);
        assert!(!provider_forwards_result_memberships(
            &module,
            &boundary,
            &non_ref_result,
        ));
    }
}
