/*
What a call that may suspend leaves live in its caller, reconstructed from
the lowered machine itself.

calls_and_outcomes.md, "Suspension": "A suspension site binds the exact call,
checked crossing, callee, and commitment to the complete ordered live
frontier. Its plan retains each value/place, type, storage role, structural
access, exact live claims, and carry requirements". While the call is parked
"the operation is incomplete and its result is not established" and "later
operations have not executed", so the frontier is what the caller will still
use after the call returns, plus what it lent the call.

Lowering publishes one site and one plan per possibly suspending call, and
the checker reconstructs both with these same functions and compares: a row
is never taken on a producer's word. Both read the module, so a plan cannot
describe anything the canonical operations do not.

Liveness is the ordinary backward dataflow over the machine's blocks. A
scalar is an SSA value. A structural root is treated the same way: it has one
producer (its operation's result, a block parameter or a machine parameter),
and every later operation that names it, a store into it or a cleanup of it
included, is a use that keeps it live. A byte literal or trivial affine
local is defined by its establishing operation's destination even though
that operation has a Unit result.

Live loans — including incoming borrows, direct local formations, multi-hop
reborrows, slices/views, aggregate-carried references, joined references,
completed call outputs, and borrowed or borrow-carrying call arguments — are
traced through descriptor flow (`loans.rs`) so every backing root stays in
the frontier even when the caller has no later source use after resumption.
*/

mod loans;

use std::collections::BTreeSet;

use crate::descriptors::row_source::DescriptorRowSource;
use semantic_vocabulary::{
    BlockId, OperationId, PlaceId, StructuralTypeId, SuspensionCrossingId, TargetMachineCallable,
    ValueId,
};
use terminal_psi::{
    Block, Operation, OperationResult, StructuralAccess, StructuralArgument, StructuralPathSegment,
    TerminalMachine, TerminalModule, TerminalSuspensionCallPlan, TerminalSuspensionCallSite,
    TerminalSuspensionCallTarget, TerminalSuspensionLiveValue, TerminalSuspensionPlace,
    TerminalSuspensionStorage, TerminalSuspensionValueLoans, TerminalSuspensionValueType,
};

use self::loans::LoanGraph;

/// A call through a machine value uses that value's public contract, not a
/// guess about the body it selects. A declared call uses its selected,
/// machine or boundary contract. Returns `None` when no contract is available.
pub fn call_may_suspend(module: &TerminalModule, operation: &Operation) -> Option<bool> {
    suspension_call(module, operation).map(|(_, may_suspend)| may_suspend)
}

/// Like `call_may_suspend`, but narrows a `CallMachine` to the union of its
/// resolved selections' published suspension contracts when `callable_values`
/// is supplied (`wiki/spec/language/effects.md#known-dynamic-selections`).
pub fn call_may_suspend_in(
    module: &TerminalModule,
    machine: semantic_vocabulary::MachineId,
    operation: &Operation,
    callable_values: Option<&crate::callable_values::CallableValueProgram<'_>>,
) -> Option<bool> {
    if let Some(call) = operation.kind.callable_invocation()
        && let Some(values) = callable_values
        && let Ok(possibilities) = crate::callable_values::resolve_callable_value(
            values,
            crate::callable_values::CallableValueQuery::Scalar {
                machine,
                value: call.callee,
                contract: call.contract,
            },
        )
        && (!possibilities.descriptors.is_empty()
            || !possibilities.inputs.is_empty()
            || !possibilities.unresolved_ceilings.is_empty())
    {
        let mut may_suspend = false;
        for descriptor_id in &possibilities.descriptors {
            let descriptor = module.execution.callables.descriptor(*descriptor_id)?;
            let target = module.machine(descriptor.machine)?;
            may_suspend |= target.published_may_suspend;
        }
        for input in &possibilities.inputs {
            may_suspend |= module
                .execution
                .callables
                .contract(input.contract)?
                .envelope
                .suspends;
        }
        for ceiling in &possibilities.unresolved_ceilings {
            may_suspend |= module
                .execution
                .callables
                .contract(*ceiling)?
                .envelope
                .suspends;
        }
        return Some(may_suspend);
    }
    call_may_suspend(module, operation)
}

fn suspension_call(
    module: &TerminalModule,
    operation: &Operation,
) -> Option<(TerminalSuspensionCallTarget, bool)> {
    if let Some(call) = operation.kind.callable_invocation() {
        let may_suspend = module
            .execution
            .callables
            .contract(call.contract)?
            .envelope
            .suspends;
        return Some((
            TerminalSuspensionCallTarget::Callable {
                callee: call.callee,
                contract: call.contract,
            },
            may_suspend,
        ));
    }
    let inputs = operation.declared_invocation()?;
    let may_suspend = match (inputs.callee, inputs.required_contract) {
        (TargetMachineCallable::Machine(body), Some(required)) => module
            .invocation_machine_contract(body, Some(required))
            .map(|contract| contract.published_may_suspend),
        (TargetMachineCallable::Machine(callee), None) => module
            .machine(callee)
            .map(|machine| machine.published_may_suspend),
        (TargetMachineCallable::Boundary(boundary), _) => module
            .boundary_machine(boundary)
            .and_then(|boundary| boundary.declaration.as_ref())
            .map(|declaration| declaration.source.published_may_suspend),
    }?;
    let target = match inputs.callee {
        TargetMachineCallable::Machine(callee) => TerminalSuspensionCallTarget::Machine(callee),
        TargetMachineCallable::Boundary(boundary) => {
            TerminalSuspensionCallTarget::Boundary(boundary)
        }
    };
    Some((target, may_suspend))
}

/// One thing liveness follows: a scalar value or a whole structural root.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Name {
    Value(ValueId),
    Root(PlaceId),
}

fn path_values(path: &[StructuralPathSegment], uses: &mut BTreeSet<Name>) {
    for segment in path {
        if let StructuralPathSegment::RuntimeIndex { index, .. } = segment {
            uses.insert(Name::Value(*index));
        }
    }
}

fn operation_uses(operation: &Operation) -> BTreeSet<Name> {
    let mut uses = BTreeSet::new();
    let mut kind = operation.kind.clone();
    kind.map_scalar_uses(&mut |value| {
        uses.insert(Name::Value(value));
        value
    });
    for (storage, _) in operation.kind.storage_uses() {
        use terminal_psi::StructuralStorageUse;
        let root = match storage {
            StructuralStorageUse::Place(root)
            | StructuralStorageUse::Canonical { root, .. }
            | StructuralStorageUse::ObservedField { root, .. } => root,
            StructuralStorageUse::Projection(projection) => {
                path_values(projection.path, &mut uses);
                projection.root
            }
            StructuralStorageUse::Element { descriptor, path } => {
                path_values(descriptor.path, &mut uses);
                path_values(path, &mut uses);
                descriptor.root
            }
            StructuralStorageUse::Type(_) => continue,
        };
        uses.insert(Name::Root(root));
    }
    for argument in operation.kind.structural_arguments() {
        uses.insert(Name::Root(argument.place));
        path_values(&argument.path, &mut uses);
    }
    uses
}

fn operation_definition(operation: &Operation) -> Option<Name> {
    match &operation.result {
        OperationResult::Unit => match &operation.kind {
            terminal_psi::OperationKind::EstablishByteSequenceLiteral { destination, .. }
            | terminal_psi::OperationKind::EstablishTrivialAffineLocal { destination } => {
                Some(Name::Root(*destination))
            }
            _ => None,
        },
        OperationResult::Scalar(value) => Some(Name::Value(value.id)),
        OperationResult::Structural(result) => Some(Name::Root(result.place)),
    }
}

fn terminator_uses(block: &Block) -> BTreeSet<Name> {
    let mut uses = BTreeSet::new();
    let mut terminator = block.terminator.clone();
    terminator.map_scalar_uses(&mut |value| {
        uses.insert(Name::Value(value));
        value
    });
    for projection in block.terminator.storage_uses() {
        uses.insert(Name::Root(projection.root));
        path_values(projection.path, &mut uses);
    }
    for arguments in block.terminator.successor_block_arguments() {
        for argument in arguments {
            uses.insert(Name::Root(argument.place));
            path_values(&argument.path, &mut uses);
        }
    }
    uses
}

/// What `block` defines on entry: its own parameters.
fn entry_definitions(block: &Block) -> impl Iterator<Item = Name> + '_ {
    block
        .parameters
        .iter()
        .map(|parameter| Name::Value(parameter.id))
        .chain(
            block
                .structural_parameters
                .iter()
                .map(|parameter| Name::Root(parameter.place)),
        )
}

/// The names live after the operation at `position` of `block`, given what
/// is live when the block ends.
fn live_after(block: &Block, position: usize, live_out: &BTreeSet<Name>) -> BTreeSet<Name> {
    let mut live = live_out.clone();
    live.extend(terminator_uses(block));
    for operation in block.operations.iter().skip(position + 1).rev() {
        if let Some(defined) = operation_definition(operation) {
            live.remove(&defined);
        }
        live.extend(operation_uses(operation));
    }
    live
}

/// What is live on entry to each block, in the order of `machine.blocks`.
fn live_in(machine: &TerminalMachine) -> Vec<BTreeSet<Name>> {
    let index = |id: BlockId| machine.blocks.iter().position(|block| block.id == id);
    let mut entering = vec![BTreeSet::new(); machine.blocks.len()];
    loop {
        let mut changed = false;
        for (position, block) in machine.blocks.iter().enumerate().rev() {
            let mut live_out = BTreeSet::new();
            for successor in block.terminator.successor_targets() {
                if let Some(successor) = index(successor) {
                    live_out.extend(entering[successor].iter().copied());
                }
            }
            let mut live = live_out;
            live.extend(terminator_uses(block));
            for operation in block.operations.iter().rev() {
                if let Some(defined) = operation_definition(operation) {
                    live.remove(&defined);
                }
                live.extend(operation_uses(operation));
            }
            for defined in entry_definitions(block) {
                live.remove(&defined);
            }
            if live != entering[position] {
                entering[position] = live;
                changed = true;
            }
        }
        if !changed {
            return entering;
        }
    }
}

pub(super) fn contains_borrows(module: &TerminalModule, ty: StructuralTypeId) -> bool {
    terminal_psi::structural_type_has_borrowed_storage_by(|id| module.structural_type(id), ty)
}

fn loans_of(
    module: &TerminalModule,
    structural_type: StructuralTypeId,
    access: StructuralAccess,
) -> TerminalSuspensionValueLoans {
    if access == StructuralAccess::Owned && !contains_borrows(module, structural_type) {
        TerminalSuspensionValueLoans::ViewFree
    } else {
        TerminalSuspensionValueLoans::Unresolved
    }
}

/// Crossings in one caller share its block liveness and the transport of its
/// reference descriptors. A machine without a live reference needs no descriptor graph.
pub struct MachineFrontiers<'a, 'r> {
    module: &'a TerminalModule,
    machine: &'a TerminalMachine,
    rows: DescriptorRowSource<'r, 'a>,
    entering: Vec<BTreeSet<Name>>,
    loan_graph: std::cell::OnceCell<LoanGraph>,
}

impl<'a, 'r> MachineFrontiers<'a, 'r> {
    pub fn new(module: &'a TerminalModule, machine: &'a TerminalMachine) -> Self {
        Self::with_rows(DescriptorRowSource::new(module), machine)
    }

    /// `new`, reading the machine's reference rows from the module's shared
    /// analyses, so the frontiers of several callers adapt each body once.
    pub fn new_in(analyses: &'r crate::ModuleAnalyses<'a>, machine: &'a TerminalMachine) -> Self {
        Self::with_rows(DescriptorRowSource::of(analyses), machine)
    }

    fn with_rows(rows: DescriptorRowSource<'r, 'a>, machine: &'a TerminalMachine) -> Self {
        Self {
            module: rows.module(),
            machine,
            rows,
            entering: live_in(machine),
            loan_graph: Default::default(),
        }
    }

    fn loan_graph(&self) -> &LoanGraph {
        self.loan_graph
            .get_or_init(|| LoanGraph::build(self.module, self.machine, &self.rows))
    }

    fn call_needs_loans(&self, call: &Operation, live: &BTreeSet<Name>) -> bool {
        let root_has_borrows = |root: PlaceId| {
            self.machine
                .structural_parameter(root)
                .is_some_and(|param| param.access != StructuralAccess::Owned)
                || self
                    .machine
                    .structural_place_type(root)
                    .is_some_and(|ty| contains_borrows(self.module, ty))
        };
        live.iter().any(|name| match *name {
            Name::Root(root) => root_has_borrows(root),
            Name::Value(_) => false,
        }) || terminal_psi::call_structural_arguments(&call.kind)
            .iter()
            .any(|arg| {
                arg.access != StructuralAccess::Owned
                    || self
                        .machine
                        .structural_place_type(arg.place)
                        .and_then(|root_ty| {
                            crate::runtime_structural_path_tip(
                                self.module.types.structural_types.iter(),
                                root_ty,
                                &arg.path,
                            )
                        })
                        .is_some_and(|tip| contains_borrows(self.module, tip.id))
            })
    }

    pub fn call_plan(
        &self,
        operation: OperationId,
        crossing: SuspensionCrossingId,
    ) -> Result<TerminalSuspensionCallPlan, &'static str> {
        let module = self.module;
        let machine = self.machine;
        let (block_position, position) = machine
            .blocks
            .iter()
            .enumerate()
            .find_map(|(block_position, block)| {
                block
                    .operations
                    .iter()
                    .position(|candidate| candidate.id == operation)
                    .map(|position| (block_position, position))
            })
            .ok_or("a suspension crossing names no operation of its machine")?;
        let block = &machine.blocks[block_position];
        let call = &block.operations[position];
        let (target, true) = suspension_call(module, call)
            .ok_or("a suspension crossing has no call with a published contract")?
        else {
            return Err("a suspension crossing is on a call that cannot suspend");
        };
        let entering = &self.entering;
        let mut live_out = BTreeSet::new();
        for successor in block.terminator.successor_targets() {
            let successor = machine
                .blocks
                .iter()
                .position(|candidate| candidate.id == successor)
                .ok_or("a suspension crossing's block leaves for an absent block")?;
            live_out.extend(entering[successor].iter().copied());
        }
        let mut live = live_after(block, position, &live_out);
        // The parked call has not completed, so its result is not established.
        if let Some(defined) = operation_definition(call) {
            live.remove(&defined);
        }

        let at = (block.id, position as u32);
        let has_loans = self.call_needs_loans(call, &live);
        if has_loans {
            self.loan_graph()
                .retain_backing_roots(module, machine, at, call, &mut live);
        }

        let scalar_type = |value: ValueId| {
            machine
                .parameters
                .iter()
                .chain(machine.blocks.iter().flat_map(|block| &block.parameters))
                .find(|declared| declared.id == value)
                .map(|declared| (declared.scalar_type, TerminalSuspensionStorage::Parameter))
                .or_else(|| {
                    machine.operations().find_map(|candidate| {
                        candidate
                            .result
                            .scalar_ref()
                            .filter(|result| result.id == value)
                            .map(|result| (result.scalar_type, TerminalSuspensionStorage::Local))
                    })
                })
        };
        let mut rows = Vec::new();
        for name in &live {
            match *name {
                Name::Value(value) => {
                    let (scalar, storage) = scalar_type(value)
                        .ok_or("a live scalar has no declaration in its machine")?;
                    rows.push(TerminalSuspensionLiveValue {
                        place: TerminalSuspensionPlace::Scalar(value),
                        value_type: TerminalSuspensionValueType::Scalar(scalar),
                        storage,
                        claim_count: 0,
                        claims: Vec::new(),
                        loans: TerminalSuspensionValueLoans::ViewFree,
                    });
                }
                Name::Root(root) => {
                    let structural_type = machine
                        .structural_place_type(root)
                        .ok_or("a live structural root has no declared type")?;
                    let parameter = machine.structural_parameter(root);
                    let (access, storage) = match parameter {
                        Some(parameter) => (parameter.access, TerminalSuspensionStorage::Parameter),
                        None => (StructuralAccess::Owned, TerminalSuspensionStorage::Local),
                    };
                    rows.push(TerminalSuspensionLiveValue {
                        place: TerminalSuspensionPlace::Structural(StructuralArgument {
                            place: root,
                            path: Vec::new(),
                            access,
                        }),
                        value_type: TerminalSuspensionValueType::Structural(structural_type),
                        storage,
                        claim_count: 0,
                        claims: Vec::new(),
                        loans: loans_of(module, structural_type, access),
                    });
                }
            }
        }
        // What the call was lent or given stays with the incomplete callee.
        for argument in terminal_psi::call_structural_arguments(&call.kind) {
            let root = machine
                .structural_place_type(argument.place)
                .ok_or("a call argument names a root with no declared type")?;
            let structural_type = crate::runtime_structural_path_tip(
                module.types.structural_types.iter(),
                root,
                &argument.path,
            )
            .ok_or("a call argument's path selects no declared type")?
            .id;
            rows.push(TerminalSuspensionLiveValue {
                place: TerminalSuspensionPlace::Structural(argument.clone()),
                value_type: TerminalSuspensionValueType::Structural(structural_type),
                storage: TerminalSuspensionStorage::CallArgument,
                claim_count: 0,
                claims: Vec::new(),
                loans: loans_of(module, structural_type, argument.access),
            });
        }
        rows.sort_by(|left, right| {
            (&left.place, left.storage, left.value_type).cmp(&(
                &right.place,
                right.storage,
                right.value_type,
            ))
        });
        let live_value_count = u32::try_from(rows.len())
            .map_err(|_| "a suspension frontier holds more rows than a plan can count")?;
        let loans = if has_loans {
            self.loan_graph()
                .populate_loans(module, machine, at, &mut rows)?
        } else {
            Default::default()
        };
        Ok(TerminalSuspensionCallPlan {
            operation,
            crossing,
            target,
            live_value_count,
            live_values: rows,
            loans,
        })
    }
}

/// The site of `plan`: the same call and crossing, with the commitment to
/// its frontier.
pub fn call_site(
    module: &TerminalModule,
    plan: &TerminalSuspensionCallPlan,
) -> TerminalSuspensionCallSite {
    TerminalSuspensionCallSite {
        operation: plan.operation,
        crossing: plan.crossing,
        target: plan.target,
        frontier_commitment: terminal_psi::suspension_frontier_commitment(&module.identities, plan),
    }
}
