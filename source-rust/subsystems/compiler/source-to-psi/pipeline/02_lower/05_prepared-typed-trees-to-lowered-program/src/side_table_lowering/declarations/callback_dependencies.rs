// Stage 05 signature inputs. Each static argument has its own slot in Stage 04's
// packed pool. A dependency starts at an invocation of that formal and travels
// back only along calls that forward it. Two formals may select the same machine.
use super::{SideTableContext, SpecId, resolve_callback_bound_signature};
use prepared_source::side_table::{ClosedCallEntry, PreparedCallTarget, PreparedSideTable};
use syntax_trees::expression::{ExpressionNode, TableCallExpression};
use syntax_trees::item::{
    CapabilityContractKind, CrashCause, MachineParameterContract, StateSignature, TypeParameter,
    TypeParameterKind,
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
    arguments: std::sync::Arc<[WaitingAxes]>,
    forwarding: std::sync::Arc<[Forwarding]>,
}

impl CallbackDependencies {
    pub(in super::super) fn forwarded_slot(&self, caller: usize, callee: usize) -> bool {
        let first = self.forwarding.partition_point(|edge| edge.callee < callee);
        self.forwarding[first..]
            .iter()
            .take_while(|edge| edge.callee == callee)
            .any(|edge| edge.caller == caller)
    }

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

    pub(in super::super) fn for_plan(
        &self,
        context: &SideTableContext<'_>,
        plan: Option<super::LoweredMachinePlan>,
    ) -> WaitingAxes {
        let Some(plan) = plan else {
            return WaitingAxes::default();
        };
        if plan.spec_id.is_some() {
            return self.for_specialization(context.prepared, plan.spec_id);
        }
        if plan.synthetic_spec.is_some() {
            return synthetic_plan_waiting_axes(context, plan);
        }
        WaitingAxes::default()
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

    pub(super) fn has_unmet_termination_premise_for_plan(
        &self,
        context: &SideTableContext<'_>,
        plan: Option<super::LoweredMachinePlan>,
    ) -> bool {
        let Some(plan) = plan else {
            return false;
        };
        if plan.spec_id.is_some() {
            return self.has_unmet_termination_premise(context, plan.spec_id);
        }
        if plan.synthetic_spec.is_some() {
            return synthetic_plan_has_unmet_termination_premise(context, plan);
        }
        false
    }

    pub(super) fn collect(context: &SideTableContext<'_>) -> Self {
        let prepared = context.prepared;
        if prepared.spec_type_args.is_empty() || prepared.closed_calls.is_empty() {
            return Self::default();
        }
        let mut arguments = vec![WaitingAxes::default(); prepared.spec_type_args.len()];
        let mut forwarded = Vec::new();
        for edge in &prepared.closed_calls {
            let Some((call, parameters, first, call_slot, call_handle)) =
                generic_call(context, edge)
            else {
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

            if matches!(
                edge.target,
                PreparedCallTarget::Boundary { .. }
                    | PreparedCallTarget::Selection { .. }
                    | PreparedCallTarget::Provider { .. }
            ) {
                record_delegated_boundary_call(
                    context,
                    DelegatedBoundaryCall {
                        call,
                        callee,
                        call_slot,
                        call_handle,
                    },
                    parameters,
                    &formal,
                    &binding,
                    &mut arguments,
                );
                continue;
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
            arguments: std::sync::Arc::from(arguments),
            forwarding: std::sync::Arc::from(forwarded),
        }
    }
}

#[derive(Clone, Copy)]
struct DelegatedBoundaryCall<'syntax> {
    call: &'syntax TableCallExpression,
    callee: Option<&'syntax ExpressionNode>,
    call_slot: u32,
    call_handle: syntax_trees::expression::ExpressionHandle,
}

fn record_delegated_boundary_call<'syntax>(
    context: &SideTableContext<'syntax>,
    site: DelegatedBoundaryCall<'syntax>,
    parameters: &'syntax [TypeParameter],
    formal: &impl Fn(&str) -> Option<usize>,
    binding: &impl Fn(usize) -> Option<(usize, WaitingAxes)>,
    arguments: &mut [WaitingAxes],
) {
    let DelegatedBoundaryCall {
        call,
        callee,
        call_slot,
        call_handle,
    } = site;
    use syntax_trees::item::{BoundaryDelegatedAxis, Item};

    let target_sym = context
        .typed
        .call_target_for_expression(call_slot)
        .and_then(symbol_resolved_trees::side_table::SymbolId::new)
        .or_else(|| {
            context
                .resolved
                .expression_symbol(context.dense_index, call_handle)
        })
        .or_else(|| {
            call.callee
                .is_valid()
                .then(|| {
                    context
                        .resolved
                        .expression_symbol(context.dense_index, call.callee)
                })
                .flatten()
        });
    let Some(target_sym) = target_sym else {
        return;
    };

    let mut boundary_param_names: Vec<&str> = Vec::new();
    let mut boundary_contracts: Vec<syntax_trees::item::CapabilityContract> = Vec::new();
    if let Some((owner_trait, ordinal)) = context.resolved.trait_method(target_sym)
        && let Some(trait_def) = context.trait_definition(owner_trait)
        && let Some(&sig_handle) = context
            .syntax
            .items
            .state_signatures(trait_def.machines)
            .get(ordinal as usize)
    {
        boundary_param_names.extend(
            context
                .syntax
                .items
                .type_parameters(trait_def.type_parameters)
                .iter()
                .map(|parameter| parameter.name.as_str(context.syntax)),
        );
        let state_signature = context.syntax.items.state_signature(sig_handle);
        boundary_param_names.extend(
            context
                .syntax
                .items
                .type_parameters(state_signature.type_parameters)
                .iter()
                .map(|parameter| parameter.name.as_str(context.syntax)),
        );
        boundary_contracts.extend(
            context
                .syntax
                .items
                .capability_contracts(state_signature.contracts)
                .iter()
                .cloned(),
        );
    } else if let Some(item_handle) = context.item_for_symbol(target_sym.raw())
        && let Item::Machine(machine_decl) = context.syntax.items.item(item_handle)
        && machine_decl.boundary
    {
        boundary_param_names.extend(
            context
                .syntax
                .items
                .type_parameters(machine_decl.type_parameters)
                .iter()
                .map(|parameter| parameter.name.as_str(context.syntax)),
        );
        boundary_contracts.extend(
            context
                .syntax
                .items
                .capability_contracts(machine_decl.contracts)
                .iter()
                .cloned(),
        );
        if let Some(&first_state) = context
            .syntax
            .items
            .state_handles(machine_decl.states)
            .first()
        {
            boundary_contracts.extend(
                context
                    .syntax
                    .items
                    .capability_contracts(context.syntax.items.state(first_state).contracts)
                    .iter()
                    .cloned(),
            );
        }
    } else {
        return;
    }

    if boundary_param_names.is_empty() {
        return;
    }

    let mut delegated_by_param = vec![WaitingAxes::default(); boundary_param_names.len()];
    let mut any_delegated = false;
    for contract in &boundary_contracts {
        let CapabilityContractKind::CallbackDelegation { axis, .. } = contract.kind else {
            continue;
        };
        let Some(binder) = contract.binding.as_ref() else {
            continue;
        };
        let Some(param_pos) = boundary_param_names
            .iter()
            .position(|&name| name == binder.as_str(context.syntax))
        else {
            continue;
        };
        any_delegated = true;
        let slot = &mut delegated_by_param[param_pos];
        match axis {
            BoundaryDelegatedAxis::Suspends => slot.suspends = true,
            BoundaryDelegatedAxis::Blocks => slot.blocks = true,
            BoundaryDelegatedAxis::Crashes(CrashCause::Trap) => slot.crashes_trap = true,
            BoundaryDelegatedAxis::Crashes(CrashCause::Abort) => slot.crashes_abort = true,
            BoundaryDelegatedAxis::Terminates => slot.terminates_premise = true,
        }
    }
    if !any_delegated {
        return;
    }

    let mut supplied_names: Vec<Option<&str>> = Vec::new();
    if call.target_is_static && call.receiver.is_valid() {
        match context.syntax.expressions.expression(call.receiver) {
            ExpressionNode::TypeExpression(reference) => {
                if let syntax_trees::types::TypeReferenceNode::Generic {
                    arguments: args, ..
                } = context.syntax.type_references.type_reference(*reference)
                {
                    for &arg_ref in context.syntax.type_references.type_reference_handles(*args) {
                        let bare = match context.syntax.type_references.type_reference(arg_ref) {
                            syntax_trees::types::TypeReferenceNode::Named(ident) => {
                                Some(ident.as_str(context.syntax))
                            }
                            _ => None,
                        };
                        supplied_names.push(bare);
                    }
                }
            }
            ExpressionNode::Name {
                application: Some(app),
                ..
            } => {
                for argument in app.arguments.iter() {
                    let bare = if let [name] = &*argument.path
                        && argument.application.is_none()
                    {
                        Some(name.as_str(context.syntax))
                    } else {
                        None
                    };
                    supplied_names.push(bare);
                }
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }
    let method_supplied = match callee {
        Some(ExpressionNode::Name {
            application: Some(application),
            ..
        }) if call.machine_arguments.is_empty() => &application.arguments[..],
        _ => &call.machine_arguments[..],
    };
    for argument in method_supplied {
        let bare = if let [name] = &*argument.path
            && argument.application.is_none()
        {
            Some(name.as_str(context.syntax))
        } else {
            None
        };
        supplied_names.push(bare);
    }

    let single_callback_formal = {
        let mut found = None;
        let mut count = 0usize;
        for parameter_position in 0..parameters.len() {
            if binding(parameter_position).is_some() {
                found = Some(parameter_position);
                count += 1;
            }
        }
        (count == 1).then_some(found).flatten()
    };

    for (param_pos, delegated_axes) in delegated_by_param.into_iter().enumerate() {
        if delegated_axes == WaitingAxes::default() {
            continue;
        }
        let caller_pos = if let Some(Some(name)) = supplied_names.get(param_pos) {
            formal(name)
        } else if supplied_names.is_empty() {
            single_callback_formal
        } else {
            None
        };
        if let Some(formal_position) = caller_pos
            && let Some((index, allowed)) = binding(formal_position)
        {
            arguments[index].include(delegated_axes.permitted(allowed));
        }
    }
}

pub(in super::super) fn state_signature_crash_causes(
    syntax: &syntax_trees::SyntaxTrees,
    signature: &StateSignature,
) -> [bool; 2] {
    let mut causes = [false, false];
    for contract in syntax.items.capability_contracts(signature.contracts) {
        match contract.kind {
            CapabilityContractKind::Crashes { cause, .. }
            | CapabilityContractKind::CallbackDelegation {
                axis: syntax_trees::item::BoundaryDelegatedAxis::Crashes(cause),
                ..
            } => match cause {
                CrashCause::Trap => causes[0] = true,
                CrashCause::Abort => causes[1] = true,
            },
            CapabilityContractKind::Ensures
            | CapabilityContractKind::EnsuresForResultCase { .. }
            | CapabilityContractKind::Requires
            | CapabilityContractKind::CallbackDelegation { .. } => {}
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
    u32,
    syntax_trees::expression::ExpressionHandle,
)> {
    let caller = context.prepared.specialization(edge.caller_spec)?;
    if caller.type_args.length == 0 {
        return None;
    }
    let source = context.machine_source_for_symbol(caller.declaration_symbol_id)?;
    let machine = context.machine_decl(source)?;
    // Do not skip `terminates?` wrappers here: a terminating callback selection
    // discharges their callback termination premise and yields a terminating
    // specialization.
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
    let call = context.syntax.expressions.call_if_present(expression)?;
    Some((
        call,
        parameters,
        slots.end - parameters.len(),
        slot,
        expression,
    ))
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

fn synthetic_plan_waiting_axes(
    context: &SideTableContext<'_>,
    plan: super::LoweredMachinePlan,
) -> WaitingAxes {
    let Some(machine) = context.machine_decl(plan.source) else {
        return WaitingAxes::default();
    };
    let parameters = context
        .syntax
        .items
        .type_parameters(context.effective_machine_type_parameters(Some(plan.source), machine));
    let raw_arguments = context.plan_type_args(&plan);
    if parameters.is_empty() || parameters.len() > raw_arguments.len() {
        return WaitingAxes::default();
    }
    let offset = raw_arguments.len() - parameters.len();
    let mut axes = WaitingAxes::default();
    for (param, &raw_arg) in parameters.iter().zip(raw_arguments[offset..].iter()) {
        if context.static_machine_source(raw_arg).is_none() {
            continue;
        }
        let mut bound = permissions(context, param, Default::default());
        if machine.terminates_guarantee {
            bound.terminates_premise = false;
        }
        axes.include(bound);
    }
    axes
}

fn synthetic_plan_has_unmet_termination_premise(
    context: &SideTableContext<'_>,
    plan: super::LoweredMachinePlan,
) -> bool {
    let Some(machine) = context.machine_decl(plan.source) else {
        return false;
    };
    if machine.terminates_guarantee {
        return false;
    }
    let parameters = context
        .syntax
        .items
        .type_parameters(context.effective_machine_type_parameters(Some(plan.source), machine));
    let raw_arguments = context.plan_type_args(&plan);
    if parameters.is_empty() || parameters.len() > raw_arguments.len() {
        return false;
    }
    let offset = raw_arguments.len() - parameters.len();
    parameters
        .iter()
        .zip(raw_arguments[offset..].iter())
        .any(|(param, &raw_arg)| {
            if context.static_machine_source(raw_arg).is_none() {
                return false;
            }
            let bound = permissions(context, param, Default::default());
            bound.terminates_premise
                && super::super::contracts::static_callback(context, raw_arg)
                    .is_some_and(|callback| !callback.terminates_guarantee)
        })
}
