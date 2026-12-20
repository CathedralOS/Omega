// Stage 05 signature inputs. Each static argument has its own slot in Stage 04's
// packed pool. A dependency starts at an invocation of that formal and travels
// back only along calls that forward it. Two formals may select the same machine.
use super::{SideTableContext, SpecId, resolve_callback_bound_signature};
use prepared_source::side_table::{ClosedCallEntry, PreparedCallTarget, PreparedSideTable};
use syntax_trees::expression::{ExpressionNode, TableCallExpression};
use syntax_trees::item::{
    CapabilityContractKind, CrashCause, Machine, MachineParameterContract, StateSignature,
    TypeParameter, TypeParameterKind,
};

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(in super::super) struct WaitingAxes {
    pub(in super::super) suspends: bool,
    pub(in super::super) blocks: bool,
    pub(in super::super) crashes_trap: bool,
    pub(in super::super) crashes_abort: bool,
    pub(in super::super) terminates_premise: bool,
}

impl WaitingAxes {
    fn include(&mut self, other: Self) {
        self.suspends |= other.suspends;
        self.blocks |= other.blocks;
        self.crashes_trap |= other.crashes_trap;
        self.crashes_abort |= other.crashes_abort;
        self.terminates_premise |= other.terminates_premise;
    }

    fn permitted(self, bound: Self) -> Self {
        Self {
            suspends: self.suspends && bound.suspends,
            blocks: self.blocks && bound.blocks,
            crashes_trap: self.crashes_trap && bound.crashes_trap,
            crashes_abort: self.crashes_abort && bound.crashes_abort,
            terminates_premise: self.terminates_premise && bound.terminates_premise,
        }
    }
}

struct Forwarding {
    callee: usize,
    caller: usize,
    allowed: WaitingAxes,
}

#[derive(Default)]
pub(in super::super) struct CallbackDependencies {
    arguments: Box<[WaitingAxes]>,
}

impl CallbackDependencies {
    pub(in super::super) fn for_specialization(
        &self,
        prepared: &PreparedSideTable,
        spec: Option<SpecId>,
    ) -> WaitingAxes {
        let mut axes = WaitingAxes::default();
        if let Some(row) = spec.and_then(|id| prepared.specialization(id))
            && let Some(arguments) = self.arguments.get(row.type_args.as_usize_range())
        {
            for &argument in arguments {
                axes.include(argument);
            }
        }
        axes
    }

    pub(super) fn has_unmet_termination_premise(
        &self,
        context: &SideTableContext<'_>,
        spec: Option<SpecId>,
    ) -> bool {
        let Some(row) = spec.and_then(|id| context.prepared.specialization(id)) else {
            return false;
        };
        let range = row.type_args.as_usize_range();
        let Some(arguments) = self.arguments.get(range.clone()) else {
            return false;
        };
        let Some(raw_args) = context.prepared.spec_type_args.get(range) else {
            return false;
        };
        arguments
            .iter()
            .zip(raw_args.iter())
            .any(|(axes, &raw_arg)| {
                axes.terminates_premise
                    && super::super::contracts::static_callback(context, raw_arg)
                        .is_some_and(|callback| !callback.terminates_guarantee)
            })
    }

    pub(super) fn collect(context: &SideTableContext<'_>) -> Self {
        let prepared = context.prepared;
        if prepared.spec_type_args.is_empty() || prepared.closed_calls.is_empty() {
            return Self::default();
        }
        let mut arguments = vec![WaitingAxes::default(); prepared.spec_type_args.len()];
        let mut forwarded = Vec::new();
        for edge in &prepared.closed_calls {
            let Some((call, parameters, first)) = generic_call(context, edge) else {
                continue;
            };
            let callee = call
                .callee
                .is_valid()
                .then(|| context.syntax.expressions.expression(call.callee));
            let formal = |name: &str| {
                parameters
                    .iter()
                    .position(|param| param.name.as_str(context.syntax) == name)
            };
            let binding = |position: usize| {
                let index = first + position;
                context.static_machine_source(*prepared.spec_type_args.get(index)?)?;
                let allowed = permissions(
                    context,
                    &parameters[position],
                    call.operational_acknowledgement,
                );
                Some((index, allowed))
            };
            if !call.receiver.is_valid()
                && let Some(ExpressionNode::Name { members, .. }) = callee
                && let [name] = context.syntax.expressions.identifier_path_members(*members)
                && let Some((index, allowed)) =
                    formal(name.as_str(context.syntax)).and_then(binding)
            {
                arguments[index].include(allowed);
            }

            let PreparedCallTarget::Machine { spec_id } = edge.target else {
                continue;
            };
            let Some(target) = prepared.specialization(spec_id) else {
                continue;
            };
            let supplied = match callee {
                Some(ExpressionNode::Name {
                    application: Some(application),
                    ..
                }) if call.machine_arguments.is_empty() => &application.arguments[..],
                _ => &call.machine_arguments[..],
            };
            // Nested helpers capture enclosing arguments positionally. At a
            // written application only a bare formal can forward its dependency.
            let mut forward = |position, callee| {
                if let Some((caller, allowed)) = binding(position) {
                    forwarded.push(Forwarding {
                        callee,
                        caller,
                        allowed,
                    });
                }
            };
            let target_slots = target.type_args.as_usize_range();
            if target.is_nested && supplied.is_empty() {
                for (position, destination) in (0..parameters.len()).zip(target_slots) {
                    forward(position, destination);
                }
            } else {
                for (argument, destination) in supplied.iter().zip(target_slots) {
                    if let [name] = &*argument.path
                        && argument.application.is_none()
                        && let Some(position) = formal(name.as_str(context.syntax))
                    {
                        forward(position, destination);
                    }
                }
            }
        }
        propagate(&mut arguments, &mut forwarded);
        Self {
            arguments: arguments.into_boxed_slice(),
        }
    }
}

fn machine_has_crash_contracts(context: &SideTableContext<'_>, machine: &Machine) -> bool {
    let syntax = context.syntax;
    if syntax
        .items
        .capability_contracts(machine.contracts)
        .iter()
        .any(|contract| matches!(contract.kind, CapabilityContractKind::Crashes { .. }))
    {
        return true;
    }
    syntax
        .items
        .state_handles(machine.states)
        .first()
        .is_some_and(|&state_handle| {
            let state = syntax.items.state(state_handle);
            syntax
                .items
                .capability_contracts(state.contracts)
                .iter()
                .any(|contract| matches!(contract.kind, CapabilityContractKind::Crashes { .. }))
        })
}

pub(in super::super) fn state_signature_crash_causes(
    syntax: &syntax_trees::SyntaxTrees,
    signature: &StateSignature,
) -> [bool; 2] {
    let mut causes = [false, false];
    for contract in syntax.items.capability_contracts(signature.contracts) {
        if let CapabilityContractKind::Crashes { cause, .. } = contract.kind {
            match cause {
                CrashCause::Trap => causes[0] = true,
                CrashCause::Abort => causes[1] = true,
            }
        }
    }
    causes
}

// Stage 04 stores local expression offsets and puts the machine's own
// parameters after any enclosing conformance arguments.
fn generic_call<'syntax>(
    context: &SideTableContext<'syntax>,
    edge: &ClosedCallEntry,
) -> Option<(
    &'syntax TableCallExpression,
    &'syntax [TypeParameter],
    usize,
)> {
    let caller = context.prepared.specialization(edge.caller_spec)?;
    if caller.type_args.length == 0 {
        return None;
    }
    let source = context.machine_source_for_symbol(caller.declaration_symbol_id)?;
    let machine = context.machine_decl(source)?;
    if !machine.suspends
        && !machine.blocks
        && !machine.terminates_guarantee
        && !machine_has_crash_contracts(context, machine)
    {
        return None;
    }
    let parameters = context
        .syntax
        .items
        .type_parameters(context.effective_machine_type_parameters(Some(source), machine));
    let slots = caller.type_args.as_usize_range();
    if parameters.is_empty() || parameters.len() > slots.len() {
        return None;
    }
    let slot = caller
        .body_expression_base
        .checked_add(edge.local_expression_index)?;
    let expression = context.dense_index.expressions.handle_at(slot as usize)?;
    let ExpressionNode::Call(call) = context.syntax.expressions.expression(expression) else {
        return None;
    };
    Some((call, parameters, slots.end - parameters.len()))
}

fn permissions(
    context: &SideTableContext<'_>,
    parameter: &TypeParameter,
    acknowledgement: language_core::CallOperationalAcknowledgement,
) -> WaitingAxes {
    let signature = match &parameter.kind {
        TypeParameterKind::Const { type_reference } => {
            resolve_callback_bound_signature(context, *type_reference)
        }
        TypeParameterKind::Machine {
            contract: Some(MachineParameterContract::Structural(signature)),
        } => Some(signature.as_ref()),
        _ => None,
    };
    match signature {
        Some(bound) => {
            let crashes = state_signature_crash_causes(context.syntax, bound);
            WaitingAxes {
                suspends: bound.suspends,
                blocks: bound.blocks,
                crashes_trap: crashes[0],
                crashes_abort: crashes[1],
                terminates_premise: !bound.terminates_guarantee,
            }
        }
        None => WaitingAxes {
            suspends: acknowledgement.suspend_modality.is_possible(),
            blocks: acknowledgement.block_modality.is_possible(),
            crashes_trap: false,
            crashes_abort: false,
            terminates_premise: false,
        },
    }
}

// Forwarding cycles settle after at most two additions per argument slot.
fn propagate(arguments: &mut [WaitingAxes], edges: &mut [Forwarding]) {
    if edges.is_empty() {
        return;
    }
    edges.sort_unstable_by_key(|edge| edge.callee);
    let mut pending: Vec<_> = arguments
        .iter()
        .enumerate()
        .filter_map(|(index, axes)| (*axes != WaitingAxes::default()).then_some(index))
        .collect();
    while let Some(callee) = pending.pop() {
        let first = edges.partition_point(|edge| edge.callee < callee);
        for edge in edges[first..]
            .iter()
            .take_while(|edge| edge.callee == callee)
        {
            let caller = edge.caller;
            let previous = arguments[caller];
            let inherited = arguments[callee].permitted(edge.allowed);
            arguments[caller].include(inherited);
            if arguments[caller] != previous {
                pending.push(caller);
            }
        }
    }
}
