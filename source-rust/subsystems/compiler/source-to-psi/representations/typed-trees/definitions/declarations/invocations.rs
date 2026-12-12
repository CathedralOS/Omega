use crate::source_state::TypedTrees;
use crate::source_state::machine::Machine;
use crate::source_state::signature::{
    AuthoredInvocation, AuthoredInvocationTarget, StateParameter, StateSignature,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum InvocationTarget {
    /// Position among the callable's entry parameters after the receiver.
    Parameter(u32),
    /// A statically selected boundary service.
    Service(symbols::SymbolHandle),
    AppliedService(semantic_vocabulary::ServiceReachId),
}

pub fn declared_signature_invocations(
    program: &TypedTrees,
    signature: &StateSignature,
) -> Result<Vec<InvocationTarget>, String> {
    let declarations = program.state_signature_invokes(signature);
    if declarations.is_empty() {
        return Ok(Vec::new());
    }
    declared_targets(
        program,
        declarations,
        program.state_signature_parameters(signature),
    )
}

pub fn declared_machine_invocations(
    program: &TypedTrees,
    machine: &Machine,
) -> Result<Vec<InvocationTarget>, String> {
    let declarations = program.machine_invokes(machine);
    if declarations.is_empty() {
        return Ok(Vec::new());
    }
    let parameters = program
        .machine_states(machine)
        .first()
        .map(|state| program.state_parameters(state))
        .unwrap_or_else(|| arena::RootRows::from(&[][..]));
    declared_targets(program, declarations, parameters)
}

pub fn machine_entry_parameters<'a>(
    program: &'a TypedTrees,
    machine: &Machine,
) -> Vec<&'a StateParameter> {
    program
        .machine_states(machine)
        .first()
        .map(|state| program.state_parameters(state).iter().collect())
        .unwrap_or_default()
}

// Entry identities are not service reach: ordinary callback traits and
// parameter bindings remain meaningful. An unresolved row must refuse the
// projection instead of publishing a narrower contract than was authored.
fn declared_targets(
    program: &TypedTrees,
    declarations: arena::RootRows<'_, AuthoredInvocation>,
    parameters: arena::RootRows<'_, StateParameter>,
) -> Result<Vec<InvocationTarget>, String> {
    let mut targets = Vec::with_capacity(declarations.len());
    for declaration in declarations {
        let target = match declaration.target {
            AuthoredInvocationTarget::Unresolved | AuthoredInvocationTarget::Undeclared => None,
            AuthoredInvocationTarget::Parameter { ordinal, symbol } => parameters
                .get(ordinal as usize)
                .filter(|parameter| parameter.symbol == symbol)
                .map(|_| InvocationTarget::Parameter(ordinal)),
            AuthoredInvocationTarget::AppliedService(id) => program
                .service_reaches
                .definition(id)
                .map(|_| InvocationTarget::AppliedService(id)),
            AuthoredInvocationTarget::Service(symbol) => program
                .trait_definition_by_symbol(symbol)
                .map(|_| InvocationTarget::Service(symbol)),
        }
        .ok_or_else(|| format!("invokes `{declaration}` has no exact retained target"))?;
        if !targets.contains(&target) {
            targets.push(target);
        }
    }
    if targets.len() > 1 {
        let key = |target: &InvocationTarget| match target {
            InvocationTarget::Parameter(index) => (0u8, *index),
            InvocationTarget::Service(symbol) => (1u8, symbol.arena_index()),
            InvocationTarget::AppliedService(id) => (2u8, id.0),
        };
        if !targets.is_sorted_by_key(key) {
            targets.sort_unstable_by_key(key);
        }
    }
    Ok(targets)
}
