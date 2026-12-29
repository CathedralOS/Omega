// Anchor for interprocedural value-range refinement on closed direct-call
// entries. When a machine is not externally reachable (so its callers are all
// known and resolved in `callable_invocations`), we collect every distinct
// selected call site targeting that machine, read each caller's proved
// `ValueRange` at the call block, and hand the edges to `forwarding` (and
// `block_inputs` for callers that pass block parameters through loops).
//
// `forwarding::resolve` propagates bounds only after every incoming edge for a
// parameter is proved, and intersects any resulting narrower range back into
// the callee's existing `selected_value_ranges` table without adding new
// registers or altering ABI contracts.

// Scope boundary: we bail out completely if any invocation target in the
// program is unresolved, and we skip any callee that requires entry integer
// normalization (external/address-taken/installation entries). A single missing
// site or unproved register vetoes the join so ranges stay sound.

mod block_inputs;
mod forwarding;
use forwarding::{Argument, Forwarding, Parameter};

use super::BoundExecutionPlan;
use super::scalar_graph::fact_transport::SelectedFunctionBundle;
use calling_conventions::ValueLocation;
use legalized_operations::{
    LegalizedFunctionAbi, LegalizedOperationPlan, LegalizedScalarArgument, LegalizedScalarCall,
};
use operation_evidence::value_ranges::ValueRange;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedBlockId, SelectedCallContract, SelectedInstruction, SelectedProgramContracts,
    VirtualRegister, VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{CallableInvocationSite, InvocationSite, MachineId, OperationId};
use std::sync::Arc;
use target_vocabulary::{CallSiteOwner, NativeCallOrigin, NativeCallTarget};
use terminal_psi::execution::callable_reach::{
    CallableInvocation, CallableInvocationTarget, ReachedCallableTarget,
};

struct DirectCall<'a> {
    caller: &'a SelectedFunctionBundle,
    block: SelectedBlockId, // Caller block where the call executes (used to query guarded ranges).
    instruction: &'a SelectedInstruction, // Selected call instruction whose `Use` operands supply the actual registers.
    arguments: &'a [LegalizedScalarArgument], // Validated scalar prefix matching `abi.scalar_parameters`.
    operation: OperationId, // Psi operation ID that pairs with `caller.function.machine` to identify the site.
}

struct Formal {
    parameter: Parameter,
    slot: usize,
    view: Option<register_model::RegisterViewId>,
    class: register_model::RegisterClassId,
    scalar: semantic_vocabulary::ScalarType,
    existing: ValueRange,
}

struct Input {
    view: register_model::RegisterViewId,
    class: register_model::RegisterClassId,
    scalar: semantic_vocabulary::ScalarType,
    argument: Argument,
}

impl Input {
    fn checked(&self, formal: &Formal) -> Option<Argument> {
        (formal.view == Some(self.view)
            && formal.class == self.class
            && formal.scalar == self.scalar)
            .then_some(self.argument)
    }
}

impl DirectCall<'_> {
    fn site(&self) -> Site {
        (self.caller.function.machine, self.operation)
    }

    fn input(
        &self,
        slot: usize,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Option<Input> {
        let LegalizedScalarArgument::Scalar { source, placement } = self.arguments.get(slot)?
        else {
            return None;
        };
        let [
            ValueLocation::Register {
                register,
                value_byte_offset: 0,
                byte_size,
            },
        ] = placement.locations.as_slice()
        else {
            return None;
        };
        let view = environment.fixed_register_view(*register)?;
        if *byte_size != placement.shape.byte_size {
            return None;
        }
        let mut inputs = self
            .instruction
            .operands
            .iter()
            .filter(|operand| operand.access.reads() && operand.fixed_view == Some(view));
        let input = inputs.next()?;
        if inputs.next().is_some() || input.access != RegisterOperandAccess::Use {
            return None;
        }
        let register = self
            .caller
            .function
            .virtual_register(input.virtual_register)?;
        if source.scalar_type != register.scalar_type || input.class != register.class {
            return None;
        }
        Some(Input {
            view,
            class: register.class,
            scalar: register.scalar_type,
            argument: Argument::from_register(self.caller, self.block, register, source.value)?,
        })
    }
}

impl Argument {
    fn from_register(
        caller: &SelectedFunctionBundle,
        block: SelectedBlockId,
        register: &VirtualRegister,
        value: semantic_vocabulary::ValueId,
    ) -> Option<Self> {
        let (VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | VirtualRegisterOrigin::InstructionResult { source_value, .. }
        | VirtualRegisterOrigin::BlockParameter { source_value, .. }) = register.origin
        else {
            return None;
        };
        if source_value != value {
            return None;
        }
        // A guard applies only at this call or transfer. The selected table
        // omits local refinements when block origin or predecessors changed.
        let range = caller
            .transport
            .selected_value_ranges
            .as_ref()?
            .range_at_block(register.id, block)?;
        Some(Argument {
            range,
            parameter: Parameter::of(caller.function.machine, register),
        })
    }
}

// Psi numbers scalar and structural inputs separately. Legalization puts
// scalar inputs first, irrespective of source order. Expose only the prefix
// that agrees with the checked site and the callee's parameter ABI.
fn scalar_arguments<'a>(
    call: &'a LegalizedScalarCall,
    invocation: &CallableInvocation,
    abi: &LegalizedFunctionAbi,
    plan: &LegalizedOperationPlan,
    caller: MachineId,
) -> Option<&'a [LegalizedScalarArgument]> {
    let (scalars, structural) = call
        .arguments
        .split_at_checked(abi.scalar_parameters.len())?;
    if scalars.len() != invocation.scalar_arguments.len()
        || structural.len() != invocation.structural_arguments.len()
        || structural.len() != abi.structural_parameters.len()
        || call.call_plan.parameters != abi.call_plan.parameters
    {
        return None;
    }
    for ((argument, &value), parameter) in scalars
        .iter()
        .zip(&invocation.scalar_arguments)
        .zip(abi.scalar_parameters.iter())
    {
        let LegalizedScalarArgument::Scalar { source, placement } = argument else {
            return None;
        };
        // The invocation keeps the checked block parameter. The call may
        // already name the exact dominating root proved by legalization.
        if source.value != plan.legalized_scalar_value(caller, value)
            || source.scalar_type != parameter.scalar_type
            || placement != &parameter.placement
        {
            return None;
        }
    }
    // Selection has already checked the address, path and borrow for each
    // structural argument. No fact about the referenced storage crosses here.
    for ((argument, location), parameter) in structural
        .iter()
        .zip(&invocation.structural_arguments)
        .zip(abi.structural_parameters.iter())
    {
        let LegalizedScalarArgument::Structural {
            semantic, target, ..
        } = argument
        else {
            return None;
        };
        if semantic.place != location.root
            || semantic.access != parameter.access
            || target.structural_type != parameter.structural_type
            || target.destination != parameter.placement
        {
            return None;
        }
    }
    Some(scalars)
}

fn direct_call<'a>(
    caller: &'a SelectedFunctionBundle,
    block: SelectedBlockId,
    instruction: &'a SelectedInstruction,
    contract: &'a SelectedCallContract,
    abi: &LegalizedFunctionAbi,
    legalized: &BoundExecutionPlan<'_>,
) -> Option<DirectCall<'a>> {
    let CallSiteOwner::Operation(operation) = contract.owner else {
        return None;
    };
    let site = CallableInvocationSite::Invocation(InvocationSite::Operation(operation));
    let reached = legalized
        .callable_invocations()
        .site(caller.function.machine, site)?;
    let call = &contract.call;
    let callee = abi.machine;
    if reached.target != ReachedCallableTarget::Declaration(callee)
        || reached.selected_machines != [callee]
        || reached.invocation.target != CallableInvocationTarget::Machine(callee)
        || call.target != NativeCallTarget::Machine(callee)
        || call.source != NativeCallOrigin::Authored
        || !contract.inline_path.is_empty()
    {
        return None;
    }
    Some(DirectCall {
        caller,
        block,
        instruction,
        operation,
        arguments: scalar_arguments(
            call,
            &reached.invocation,
            abi,
            legalized.plan(),
            caller.function.machine,
        )?,
    })
}

type Site = (MachineId, OperationId);

// 'direct_call' has already matched each selected record to a checked
// site of this callee. Matching the count proves completeness only if
// those sites are distinct. One missing register proof vetoes the join.
fn join_inputs<Key: Ord>(
    expected: usize,
    mut inputs: impl ExactSizeIterator<Item = Option<(Key, ValueRange)>>,
) -> Option<ValueRange> {
    if expected != inputs.len() {
        return None;
    }
    let (mut previous, mut range) = inputs.next()??;
    for input in inputs {
        let (site, next) = input?;
        if site <= previous {
            return None;
        }
        previous = site;
        range = range.union(next);
    }
    Some(range)
}

pub(crate) fn expected_sites(
    contracts: &SelectedProgramContracts,
    legalized: &BoundExecutionPlan<'_>,
) -> Vec<MachineId> {
    let reach = legalized.callable_invocations();
    if reach.invocations.is_empty()
        || reach
            .invocations
            .iter()
            .any(|call| !call.targets_are_resolved())
    {
        return Vec::new();
    }
    // Every selected call must match a distinct checked site. Count the sites
    // independently so a deleted call cannot strengthen a universal bound.
    let mut expected = Vec::new();
    for reached in &reach.invocations {
        if let ReachedCallableTarget::Declaration(machine) = reached.target
            && !contracts.requires_entry_integer_normalization(machine)
        {
            expected.push(machine);
        }
    }
    expected.sort_unstable();
    expected
}

/// Build incoming bounds before selection. Only authored, resolved operation
/// sites with the exact checked ABI can contribute. Missing arguments, duplicate
/// sites and unrepresented edges veto a parameter through the same join as ISel.
pub(crate) fn from_legalized<Workers: legalized_operations::function_ranges::FunctionRanges>(
    expected: &[MachineId],
    functions: &[&legalized_operations::LegalizedScalarFunction],
    slabs: &[&legalized_operations::LegalizedSlab],
    legalized: &BoundExecutionPlan<'_>,
) -> (Updates, Vec<usize>) {
    use legalized_operations::LegalizedScalarInstructionKind as Kind;
    use semantic_vocabulary::IntegerValue;
    let plan = legalized.plan();
    let parts =
        legalized_operations::function_ranges::map_ranges::<Workers, _>(functions.len(), |range| {
            let mut local_incoming = Vec::new();
            let mut constants = Vec::new();
            for index in range {
                let caller = functions[index];
                let slab = slabs.get(index).copied();
                if slab.is_some_and(|body| body.cold_calls.is_empty()) {
                    continue;
                }
                let machine = caller.machine;
                let origins = plan.inlined_origins_for(machine);
                constants.clear();
                let compact = slab
                    .into_iter()
                    .flat_map(|body| body.ops.iter().map(move |row| (body, row)));
                let literals = compact.clone().filter_map(|(body, row)| {
                    Some((
                        body.constant(row)?,
                        body.op_meta[row.cold_meta_idx as usize].definition_site?,
                    ))
                });
                for (number, result) in literals.chain(caller.instructions().filter_map(|row| {
                    let Kind::Constant(number) = row.kind else {
                        return None;
                    };
                    Some((number, row.result?))
                })) {
                    let value = match number {
                        IntegerValue::Signed(value) => Some(value),
                        IntegerValue::Unsigned(value) => i128::try_from(value).ok(),
                    };
                    if let Some(value) = value {
                        constants.push((result.value, result.scalar_type.as_checking(), value));
                    }
                }
                constants.sort_unstable_by_key(|row| row.0);
                let calls = compact.filter_map(|(body, row)| {
                    Some((
                        body.op_meta[row.cold_meta_idx as usize].operation,
                        body.call(row)?,
                    ))
                });
                for (operation, call) in calls.chain(caller.instructions().filter_map(|row| {
                    let Kind::Call(call) = &row.kind else {
                        return None;
                    };
                    Some((row.operation, call.as_ref()))
                })) {
                    let NativeCallTarget::Machine(callee) = call.target else {
                        continue;
                    };
                    if expected.binary_search(&callee).is_err() {
                        continue;
                    }
                    let checked = || {
                        if call.source != NativeCallOrigin::Authored
                            || origins.is_some_and(|table| {
                                table.resolve_operation(machine, operation) != (machine, operation)
                            })
                        {
                            return None;
                        }
                        let site = CallableInvocationSite::Invocation(InvocationSite::Operation(
                            operation,
                        ));
                        let reached = legalized.callable_invocations().site(machine, site)?;
                        if reached.target != ReachedCallableTarget::Declaration(callee)
                            || reached.selected_machines != [callee]
                            || reached.invocation.target
                                != CallableInvocationTarget::Machine(callee)
                        {
                            return None;
                        }
                        let abi = plan.function_abi(callee)?;
                        scalar_arguments(call, &reached.invocation, abi, plan, machine)
                    };
                    let inputs = checked().map(|arguments| {
                        arguments
                            .iter()
                            .map(|argument| {
                                let LegalizedScalarArgument::Scalar { source, .. } = argument
                                else {
                                    return None;
                                };
                                let carrier = ValueRange::from_scalar_type(source.scalar_type)?;
                                if let Some(parameter) =
                                    caller.parameters.iter().find(|parameter| {
                                        parameter.value == source.value
                                            && parameter.scalar_type.as_checking()
                                                == source.scalar_type
                                    })
                                {
                                    let range = plan
                                        .proved_value_ranges
                                        .machine(machine)
                                        .and_then(|ranges| ranges.parameter(source.value))
                                        .unwrap_or(carrier);
                                    return Some(Argument {
                                        range,
                                        parameter: Some(Parameter::entry(machine, parameter)),
                                    });
                                }
                                let position = constants
                                    .binary_search_by_key(&source.value, |row| row.0)
                                    .ok()?;
                                let (_, scalar, number) = constants[position];
                                if scalar != source.scalar_type {
                                    return None;
                                }
                                let range = carrier.intersect(ValueRange::new(number, number)?)?;
                                Some(Argument {
                                    range,
                                    parameter: None,
                                })
                            })
                            .collect::<Vec<_>>()
                    });
                    local_incoming.push((callee, (machine, operation), inputs, index));
                }
            }
            local_incoming
        });
    let total_incoming: usize = parts.iter().map(Vec::len).sum();
    let mut incoming = Vec::with_capacity(total_incoming);
    for part in parts {
        incoming.extend(part);
    }
    incoming.sort_unstable_by_key(|row| (row.0, row.1));
    let mut forwarding = Forwarding::default();
    let mut observe = vec![false; functions.len()];
    for calls in incoming.chunk_by(|left, right| left.0 == right.0) {
        let machine = calls[0].0;
        let Ok(index) = functions.binary_search_by_key(&machine, |function| function.machine)
        else {
            continue;
        };
        // The slab scan proves constants and direct entry forwarding. For
        // computed values and branch-local guards, observe every caller of
        // this callee so the selected join still covers every checked site.
        if calls.iter().any(|(_, _, arguments, caller)| {
            arguments.as_ref().is_some_and(|arguments| {
                arguments.iter().any(|argument| {
                    argument.is_none_or(|input| {
                        input.parameter.is_some() && functions[*caller].blocks.len() > 1
                    })
                })
            })
        }) {
            observe[index] = true;
        }
        let start = expected.partition_point(|&id| id < machine);
        let count = expected[start..].partition_point(|&id| id == machine);
        for (slot, parameter) in functions[index].parameters.iter().enumerate() {
            let Some(carrier) = ValueRange::from_scalar_type(parameter.scalar_type.as_checking())
            else {
                continue;
            };
            let existing = plan
                .proved_value_ranges
                .machine(machine)
                .and_then(|ranges| ranges.parameter(parameter.value))
                .unwrap_or(carrier);
            forwarding.record(
                Parameter::entry(machine, parameter),
                existing,
                count,
                calls.iter().map(|(_, site, arguments, _)| {
                    Some((*site, (*arguments.as_ref()?.get(slot)?)?))
                }),
            );
        }
    }
    let mut indices: Vec<_> = observe
        .iter()
        .copied()
        .enumerate()
        .filter_map(|(index, needed)| needed.then_some(index))
        .collect();
    // A block parameter may itself depend on an entry parameter. Include
    // its entire incoming chain, visiting recursive callers only once.
    let mut cursor = 0;
    while cursor < indices.len() {
        let machine = functions[indices[cursor]].machine;
        cursor += 1;
        let start = incoming.partition_point(|row| row.0 < machine);
        for &(_, _, _, caller) in incoming[start..].iter().take_while(|row| row.0 == machine) {
            if !observe[caller] {
                observe[caller] = true;
                indices.push(caller);
            }
        }
    }
    indices.sort_unstable();
    (Updates(forwarding.resolve()), indices)
}

type CallRecord = (MachineId, Option<(Site, std::ops::Range<usize>)>);

/// A range owns its call records and scalar argument slab. No references to
/// selected instructions cross the selection worker boundary in these facts.
#[derive(Default)]
pub(crate) struct CallerFacts {
    calls: Vec<CallRecord>,
    inputs: Vec<Option<Input>>,
    formals: Vec<Formal>,
    blocks: Vec<(MachineId, Forwarding)>,
}

impl CallerFacts {
    pub(crate) fn record(
        &mut self,
        caller: &SelectedFunctionBundle,
        contracts: &SelectedProgramContracts,
        legalized: &BoundExecutionPlan<'_>,
        environment: &ValidatedTargetRegisterEnvironment,
    ) {
        let machine = caller.function.machine;
        if !contracts.requires_entry_integer_normalization(machine)
            && let Some(ranges) = &caller.transport.selected_value_ranges
        {
            for &(id, existing) in ranges.register_ranges.iter() {
                if let Some(register) = caller.function.virtual_register(id)
                    && let VirtualRegisterOrigin::EntryParameter {
                        parameter_index, ..
                    } = register.origin
                    && let Some(parameter) = Parameter::of(machine, register)
                {
                    self.formals.push(Formal {
                        parameter,
                        slot: parameter_index,
                        view: register.entry_fixed_view,
                        class: register.class,
                        scalar: register.scalar_type,
                        existing,
                    });
                }
            }
        }
        let first = self.inputs.len();
        let mut records: Vec<_> = caller.function.calls.iter().collect();
        records.sort_unstable_by_key(|row| row.instruction);
        for block in &caller.function.blocks {
            let terminator = terminator_instruction(&block.terminator);
            for instruction in block.instructions.iter().chain(std::iter::once(terminator)) {
                let Some(callee) = instruction.kind.machine_callee() else {
                    continue;
                };
                if contracts.requires_entry_integer_normalization(callee) {
                    continue;
                }
                let at = records.partition_point(|row| row.instruction < instruction.id);
                let call = records
                    .get(at)
                    .filter(|row| {
                        row.instruction == instruction.id
                            && records
                                .get(at + 1)
                                .is_none_or(|next| next.instruction != instruction.id)
                    })
                    .and_then(|row| {
                        let abi = contracts.function_abi(callee)?;
                        direct_call(caller, block.id, instruction, row, abi, legalized)
                    });
                let site = call.map(|call| {
                    let start = self.inputs.len();
                    self.inputs.extend(
                        (0..call.arguments.len()).map(|slot| call.input(slot, environment)),
                    );
                    (call.site(), start..self.inputs.len())
                });
                self.calls.push((callee, site));
            }
        }
        if self.inputs[first..]
            .iter()
            .flatten()
            .any(|input| input.argument.parameter.is_some_and(Parameter::is_block))
        {
            let mut transfers = Forwarding::default();
            block_inputs::record(caller, &mut transfers);
            self.blocks.push((machine, transfers));
        }
    }
}

#[derive(Default)]
pub(crate) struct Updates(Vec<(Parameter, ValueRange)>);

/// Only compact records participate in the global solve. Graph ownership
/// stays with the producer until individual functions consume the result.
pub(crate) fn resolve(expected: &[MachineId], facts: Vec<CallerFacts>) -> Option<Updates> {
    if expected.is_empty() {
        return Some(Updates(Vec::new()));
    }
    let mut formals: Vec<_> = facts.iter().flat_map(|part| &part.formals).collect();
    formals.sort_unstable_by_key(|formal| formal.parameter.machine);
    let mut incoming: Vec<_> = facts
        .iter()
        .flat_map(|part| {
            part.calls.iter().map(|(machine, record)| {
                (
                    *machine,
                    record
                        .as_ref()
                        .map(|(site, span)| (*site, &part.inputs[span.clone()])),
                )
            })
        })
        .collect();
    incoming.sort_unstable_by_key(|(id, call)| (*id, call.map(|(site, _)| site)));

    let mut forwarding = Forwarding::default();
    for calls in incoming.chunk_by(|left_entry, right_entry| left_entry.0 == right_entry.0) {
        let machine = calls[0].0;
        let start = expected.partition_point(|&id| id < machine);
        let count = expected[start..].partition_point(|&id| id == machine);
        let start = formals.partition_point(|formal| formal.parameter.machine < machine);
        for formal in formals[start..]
            .iter()
            .take_while(|formal| formal.parameter.machine == machine)
        {
            forwarding.record(
                formal.parameter,
                formal.existing,
                count,
                calls.iter().map(|(_, call)| {
                    let (site, inputs) = (*call)?;
                    Some((site, inputs.get(formal.slot)?.as_ref()?.checked(formal)?))
                }),
            );
        }
    }
    let callers = forwarding.block_callers();
    let mut blocks: Vec<_> = facts.into_iter().flat_map(|part| part.blocks).collect();
    blocks.sort_unstable_by_key(|row| row.0);
    for (machine, block) in blocks {
        if callers.binary_search(&machine).is_ok() {
            forwarding.append(block)?;
        }
    }
    Some(Updates(forwarding.resolve()))
}

impl Updates {
    pub(crate) fn refine(&mut self, selected: Self) -> Option<()> {
        self.0.extend(selected.0);
        self.0.sort_unstable_by_key(|row| row.0);
        let mut count = 0;
        for index in 0..self.0.len() {
            let (parameter, range) = self.0[index];
            if count > 0 && self.0[count - 1].0 == parameter {
                let previous = &mut self.0[count - 1].1;
                *previous = previous.intersect(range)?;
            } else {
                self.0[count] = (parameter, range);
                count += 1;
            }
        }
        self.0.truncate(count);
        Some(())
    }

    // Refine a parameter and its canonical, single-definition copies together.
    // Never introduce a new register into the projected range table.
    pub(crate) fn apply(&self, bundle: &mut SelectedFunctionBundle) {
        let machine = bundle.function.machine;
        let start = self.0.partition_point(|row| row.0.machine < machine);
        let count = self.0[start..].partition_point(|row| row.0.machine == machine);
        if count == 0 {
            return;
        }
        let changes = &self.0[start..start + count];
        let Some(ranges) = &mut bundle.transport.selected_value_ranges else {
            return;
        };
        for (id, range) in Arc::make_mut(&mut Arc::make_mut(ranges).register_ranges) {
            let Some(parameter) = bundle
                .function
                .virtual_register(*id)
                .and_then(|register| Parameter::of(machine, register))
            else {
                continue;
            };
            if let Ok(at) = changes.binary_search_by_key(&parameter, |row| row.0)
                && let Some(narrower) = range.intersect(changes[at].1)
            {
                *range = narrower;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_ranges_require_every_distinct_site_and_argument() {
        let machine = MachineId::new(1).unwrap();
        let other = MachineId::new(2).unwrap();
        let first = OperationId::new(1).unwrap();
        let second = OperationId::new(2).unwrap();
        let byte = ValueRange { min: 0, max: 255 };
        let literal = Some(((machine, first), ValueRange { min: 7, max: 7 }));
        let returned = Some(((machine, second), byte));
        let wider = Some(((other, first), ValueRange { min: 256, max: 256 }));
        let join = |count, inputs: &[Option<(Site, ValueRange)>]| {
            join_inputs(count, inputs.iter().copied())
        };
        assert_eq!(join(2, &[literal, returned]), Some(byte));
        assert_eq!(
            join(3, &[literal, returned, wider]),
            ValueRange::new(0, 256)
        );
        assert_eq!(join(0, &[]), None);
        assert_eq!(join(3, &[literal, returned]), None);
        assert_eq!(join(2, &[literal, returned, wider]), None);
        assert_eq!(join(3, &[literal, returned, returned]), None);
        assert_eq!(join(3, &[literal, None, wider]), None);
        assert_eq!(join(2, &[None, returned]), None);
    }
}
