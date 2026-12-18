// Validates `ProofApplicationScope` tables: declarations, callable headers, disjoint recursive
// components, unique emitted callable associations, machine state ownership, and static bindings.

use super::super::super::wire::require_increasing;
use crate::codec_error::{CodecError, malformed};
use terminal_psi::{
    ProofApplicationScope, ProofDeclarationId, ProofScopeDeclaration, TargetMachineCallable,
    TerminalIdentityIndex, TerminalIdentityTable,
};

// Bitmask flags packed into a single `decl_flags` byte vector indexed by `ProofDeclarationId`
// to track uniqueness across recursive bodies, callable associations, planned machines, and call
// summaries without separate hash sets.
const FLAG_RECURSIVE_BODY: u8 = 1 << 0;
const FLAG_BOUND_DECL: u8 = 1 << 1;
const FLAG_MACHINE: u8 = 1 << 2;
const FLAG_SUMMARY: u8 = 1 << 3;

fn all_distinct_by<T, K: Copy + Ord>(items: &[T], key: impl Fn(&T) -> K) -> bool {
    if items.len() <= 16 {
        for (index, left) in items.iter().enumerate() {
            let left_key = key(left);
            if items[index + 1..]
                .iter()
                .any(|right| key(right) == left_key)
            {
                return false;
            }
        }
        return true;
    }
    let mut keys: Vec<K> = items.iter().map(key).collect();
    keys.sort_unstable();
    keys.windows(2).all(|pair| pair[0] != pair[1])
}

pub(crate) fn validate(
    scope: &ProofApplicationScope,
    identities: &TerminalIdentityTable,
) -> Result<(), CodecError> {
    let decl_count = scope.declarations.storage_slice().len();
    let decl_slot = |identity: ProofDeclarationId| -> Option<usize> {
        let position = usize::try_from(identity.0.checked_sub(1)?).ok()?;
        (position < decl_count).then_some(position)
    };
    let declaration = |identity: ProofDeclarationId| -> Result<usize, CodecError> {
        decl_slot(identity).ok_or(CodecError::MalformedStructuralFoundation(
            "proof scope references an absent declaration",
        ))
    };
    let text = |identity: TerminalIdentityIndex| {
        if identities
            .text(identity)
            .is_some_and(|text| !text.is_empty())
        {
            Ok(())
        } else {
            malformed("proof scope declaration lost its portable identity")
        }
    };
    for (_, row) in scope.declarations.iter() {
        match row {
            ProofScopeDeclaration::Missing => {
                return malformed("proof scope declaration is absent");
            }
            ProofScopeDeclaration::Unavailable(reason) => {
                if reason.is_empty() {
                    return malformed("unavailable proof declaration has no reason");
                }
            }
            ProofScopeDeclaration::Nominal(identity) => text(*identity)?,
            ProofScopeDeclaration::Operator(requirement) => {
                text(requirement.declaration().identity())?;
                if requirement.overload().is_empty() {
                    return malformed("proof scope operator lost its exact overload");
                }
            }
            ProofScopeDeclaration::Callable(row) => {
                for identity in super::super::declaration_identity_references(row) {
                    text(identity)?;
                }
            }
        }
    }
    require_increasing(
        scope
            .callable_headers
            .iter()
            .map(|(_, header)| header.declaration),
        "proof callable headers by declaration",
    )?;
    for (_, header) in scope.callable_headers.iter() {
        declaration(header.declaration)?;
        if let Err(reason) = &header.compiler_evaluation
            && reason.is_empty()
        {
            return malformed("unavailable compiler-evaluation facts have no reason");
        }
        if let Ok(facts) = &header.compiler_evaluation {
            if facts.name.is_empty() {
                return malformed("compiler-evaluation display name is absent");
            }
            if let semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(package) =
                facts.custody
                && header.package != Some(package)
            {
                return malformed(
                    "compiler-evaluation custody differs from its exact callable header",
                );
            }
            if let Err(reason) = &facts.selections
                && reason.is_empty()
            {
                return malformed("uncovered compiler-evaluation selections have no reason");
            }
        }
        match &header.callable {
            Ok(callable) => {
                text(*callable)?;
                if let Some(ProofScopeDeclaration::Callable(description)) =
                    scope.declaration(header.declaration)
                    && description.callable != *callable
                {
                    return malformed("callable header differs from its full declaration");
                }
            }
            Err(reason) if reason.is_empty() => {
                return malformed("unavailable callable header has no reason");
            }
            Err(_) => {}
        }
        match &header.synchronous_invocations {
            Ok(targets) => {
                for target in targets {
                    text(target.declaration)?;
                    if let Some(application) = target.application {
                        text(application)?;
                    }
                }
            }
            Err(reason) if reason.is_empty() => {
                return malformed("unavailable synchronous invocation facts have no reason");
            }
            Err(_) => {}
        }
    }
    let mut decl_flags = vec![0u8; decl_count];
    for (_, owner) in scope.pending_evaluation_conditions.iter() {
        if owner.0 != 0 {
            declaration(*owner)?;
        }
    }
    for (_, component) in scope.recursive_components.iter() {
        let members = scope.recursive_members.span(component.members).ok_or(
            CodecError::MalformedStructuralFoundation(
                "checked recursive component lost its members",
            ),
        )?;
        if members.is_empty() {
            return malformed("checked recursive component has no members");
        }
        for member in members {
            let slot = declaration(*member)?;
            if decl_flags[slot] & FLAG_RECURSIVE_BODY != 0 {
                return malformed("checked recursive body belongs to competing components");
            }
            decl_flags[slot] |= FLAG_RECURSIVE_BODY;
        }
        let calls = scope.recursive_calls.span(component.calls).ok_or(
            CodecError::MalformedStructuralFoundation("checked recursive component lost its calls"),
        )?;
        for call in calls {
            if !members.contains(&call.caller) || !members.contains(&call.callee) {
                return malformed("checked recursive call leaves its component");
            }
            let machine = scope
                .calls
                .machines()
                .iter()
                .find_map(|(_, row)| (row.machine == call.caller).then_some(row))
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "checked recursive caller has no call summary",
                ))?;
            let edges = scope.calls.calls.span(machine.calls).ok_or(
                CodecError::MalformedStructuralFoundation(
                    "checked recursive caller lost its calls",
                ),
            )?;
            let edge = edges.get(call.call_ordinal as usize).ok_or(
                CodecError::MalformedStructuralFoundation(
                    "checked recursive call ordinal is absent",
                ),
            )?;
            let callee = scope.plan.machines.iter().find_map(|(_, row)| {
                (row.machine == edge.callee
                    || scope
                        .plan
                        .symbols
                        .span_or_empty(row.states)
                        .contains(&edge.callee))
                .then_some(row.machine)
            });
            if callee != Some(call.callee) {
                return malformed("checked recursive call differs from its exact body edge");
            }
        }
    }
    let mut callables: Vec<TargetMachineCallable> = Vec::with_capacity(scope.callables.len());
    for (_, row) in scope.callables.iter() {
        let terminal_psi::ProofCallableAssociation::Callable {
            declaration: owner,
            callable,
        } = row
        else {
            return malformed("proof scope callable association is absent");
        };
        let slot = declaration(*owner)?;
        if decl_flags[slot] & FLAG_BOUND_DECL != 0 {
            return malformed("proof scope has an ambiguous emitted callable association");
        }
        decl_flags[slot] |= FLAG_BOUND_DECL;
        callables.push(*callable);
    }
    if !all_distinct_by(&callables, |callable| *callable) {
        return malformed("proof scope has an ambiguous emitted callable association");
    }
    let plan = &scope.plan;
    for (_, identity) in plan.symbols.iter() {
        declaration(*identity)?;
    }
    let mut state_owners = vec![ProofDeclarationId(0); decl_count];
    for (_, row) in plan.machines.iter() {
        if let Some(slot) = decl_slot(row.machine) {
            state_owners[slot] = row.machine;
        }
    }
    for (_, row) in plan.machines.iter() {
        let machine_slot = declaration(row.machine)?;
        if decl_flags[machine_slot] & FLAG_MACHINE != 0 {
            return malformed("proof scope repeats a machine");
        }
        decl_flags[machine_slot] |= FLAG_MACHINE;
        let states =
            plan.symbols
                .span(row.states)
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "proof scope lost its state span",
                ))?;
        if !all_distinct_by(states, |state| *state) {
            return malformed("proof scope state has ambiguous ownership");
        }
        for state in states {
            let slot = declaration(*state)?;
            let existing = state_owners[slot];
            if existing.0 != 0 && existing != row.machine {
                return malformed("proof scope state has ambiguous ownership");
            }
            state_owners[slot] = row.machine;
        }
        let binders =
            plan.symbols
                .span(row.binders)
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "proof scope lost its binder span",
                ))?;
        if !all_distinct_by(binders, |binder| *binder) {
            return malformed("proof scope repeats a static binder");
        }
    }
    for (_, row) in plan.declaration_dependencies.iter() {
        declaration(row.declaration)?;
    }
    for (_, (requirement, realization)) in plan.provider_candidates.iter() {
        declaration(*requirement)?;
        declaration(*realization)?;
    }
    let graph = &scope.calls;
    for (_, row) in graph.machines().iter() {
        let Some(slot) = decl_slot(row.machine) else {
            return malformed("proof scope has an unknown or repeated call summary");
        };
        if decl_flags[slot] & FLAG_MACHINE == 0 || decl_flags[slot] & FLAG_SUMMARY != 0 {
            return malformed("proof scope has an unknown or repeated call summary");
        }
        decl_flags[slot] |= FLAG_SUMMARY;
    }
    for (_, call) in graph.calls.iter() {
        for identity in [call.binder, call.callee, call.state, call.operator] {
            if identity.0 != 0 {
                declaration(identity)?;
            }
        }
    }
    for arguments in graph
        .calls
        .iter()
        .map(|(_, call)| call.arguments)
        .chain(graph.bindings.iter().map(|(_, binding)| binding.arguments))
    {
        let bindings =
            graph
                .bindings
                .span(arguments)
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "proof scope lost its binding span",
                ))?;
        if !all_distinct_by(bindings, |binding| binding.parameter) {
            return malformed("proof scope static application repeats a parameter");
        }
    }
    for (_, binding) in graph.bindings.iter() {
        declaration(binding.parameter)?;
        declaration(binding.selected)?;
    }
    for (_, cleanup) in graph.cleanup.iter() {
        declaration(*cleanup)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use semantic_vocabulary::MachineId;

    use super::*;
    use arena::HandleSpan;
    use proof_applications::{ProofApplicationCall, ProofApplicationMachine, ProofStaticBinding};
    use terminal_psi::TerminalIdentityTableBuilder;

    fn scope() -> (ProofApplicationScope, TerminalIdentityTable) {
        let mut identities = TerminalIdentityTableBuilder::default();
        let identity = identities.intern("same nominal name");
        let mut scope = ProofApplicationScope::default();
        for _ in 0..4 {
            scope
                .declarations
                .insert(ProofScopeDeclaration::Nominal(identity));
        }
        scope.plan.machines.insert(ProofApplicationMachine {
            machine: ProofDeclarationId(1),
            product_selected: true,
            ..Default::default()
        });
        scope.plan.machines.insert(ProofApplicationMachine {
            machine: ProofDeclarationId(2),
            product_selected: true,
            ..Default::default()
        });
        (scope, identities.build())
    }

    #[test]
    fn proof_scope_rejects_ambiguous_state_owners_and_static_bindings() {
        let (mut scope, identities) = scope();
        let state = scope.plan.symbols.insert_many([ProofDeclarationId(3)]);
        scope
            .plan
            .machines
            .for_each_mut(|_, row| row.states = state);
        assert!(matches!(
            validate(&scope, &identities),
            Err(CodecError::MalformedStructuralFoundation(
                "proof scope state has ambiguous ownership"
            ))
        ));
        scope
            .plan
            .machines
            .for_each_mut(|_, row| row.states = HandleSpan::default());
        let arguments = scope.calls.bindings.insert_many([
            ProofStaticBinding {
                parameter: ProofDeclarationId(3),
                selected: ProofDeclarationId(1),
                ..Default::default()
            },
            ProofStaticBinding {
                parameter: ProofDeclarationId(3),
                selected: ProofDeclarationId(2),
                ..Default::default()
            },
        ]);
        scope.calls.calls.insert(ProofApplicationCall {
            arguments,
            ..Default::default()
        });
        assert!(matches!(
            validate(&scope, &identities),
            Err(CodecError::MalformedStructuralFoundation(
                "proof scope static application repeats a parameter"
            ))
        ));
    }

    #[test]
    fn proof_scope_rejects_ambiguous_callable_associations() {
        let (scope, identities) = scope();
        let body =
            |number| terminal_psi::TargetMachineCallable::Machine(MachineId::new(number).unwrap());
        for (second_owner, second_callable) in [(1, body(2)), (2, body(1))] {
            let mut duplicate = scope.clone();
            for (owner, callable) in [(1, body(1)), (second_owner, second_callable)] {
                duplicate
                    .callables
                    .insert(terminal_psi::ProofCallableAssociation::Callable {
                        declaration: ProofDeclarationId(owner),
                        callable,
                    });
            }
            assert!(matches!(
                validate(&duplicate, &identities),
                Err(CodecError::MalformedStructuralFoundation(
                    "proof scope has an ambiguous emitted callable association"
                ))
            ));
        }
    }
}
