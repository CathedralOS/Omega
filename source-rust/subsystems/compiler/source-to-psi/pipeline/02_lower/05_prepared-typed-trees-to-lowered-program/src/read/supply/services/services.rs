//! Keep each callable's authored permissions separate from what its body reaches.
//! Private omitted axes are inferred from actual calls, never from callers or a
//! list of eligible implementations. Published axes are checked as ceilings.
pub(crate) use crate::read::unavailable;

use crate::publication::identity as foreign;
use crate::publication::reach::SourceInvocation as Invocation;
use crate::source_state::TypedTrees;
use crate::source_state::signature::{
    AuthoredInvocation, AuthoredInvocationTarget, StateSignature,
};
use semantic_vocabulary::{MachineId, ServiceReachId, ServiceReachRowId};
use source_declarations::{TerminationGuarantee, TerminationInterface};
use terminal_check_tables::Checked;
use terminal_psi::TerminalCallableTermination;

mod bindings;
mod call_collector;
mod envelopes;
mod policies;
mod witness_stubs;

pub(in crate::read) use policies::Policy;

/// Preserve the selected field path when a private body invokes a callable
/// through a formal record, including a field of an opened package.
pub(crate) fn projected_invocations(
    machine: MachineId,
    signature: &crate::body::Signature,
    body: &crate::body::Body,
    records: &arena::IdTable<semantic_vocabulary::StructuralTypeId, crate::body::RecordType>,
    invocations: &mut Vec<terminal_psi::TerminalCallableInvocation>,
) -> Checked<()> {
    let calls = call_collector::CallCollector::for_body(machine, signature, body, records)?;
    for selection in calls
        .sites
        .iter()
        .flat_map(|site| &site.selected_parameters)
    {
        if let Invocation::ProjectedParameter { parameter, path } = selection
            .invocation(&[], false)
            .ok_or_else(|| foreign(machine, "the selected reference has no callable value"))?
        {
            invocations.push(
                terminal_psi::TerminalCallableInvocation::ProjectedParameter { parameter, path },
            );
        }
    }
    Ok(())
}

pub(in crate::read) fn service(
    typed: &TypedTrees,
    context: MachineId,
    id: ServiceReachId,
) -> Checked<ServiceReachId> {
    typed
        .service_reaches
        .definition(id)
        .ok_or_else(|| foreign(context, "service permission names an absent declaration"))?;
    Ok(typed.service_reaches.canonical_id(id))
}

pub(in crate::read) fn service_closure(
    typed: &TypedTrees,
    context: MachineId,
    roots: &[ServiceReachId],
) -> Checked<Vec<ServiceReachId>> {
    crate::publication::reach::source_closure(typed, context, roots)
}

pub(crate) fn finite_reach(
    typed: &TypedTrees,
    context: MachineId,
    mut row: ServiceReachRowId,
) -> Checked<Vec<ServiceReachId>> {
    let mut active = Vec::new();
    loop {
        if row.0 == 0 {
            return Err(unavailable(context, "callable has an open service ceiling"));
        }
        if row.0 as usize > typed.service_reach_rows.len() {
            return Err(foreign(context, "callable has a stale service ceiling row"));
        }
        match typed.service_reach_rows.abstract_bound(row) {
            Some(bound) => {
                if active.contains(&row) {
                    return Err(foreign(
                        context,
                        "callable has a cyclic service ceiling row",
                    ));
                }
                active.push(row);
                row = bound;
            }
            None => return service_closure(typed, context, typed.service_reach_rows.services(row)),
        }
    }
}

pub(in crate::read) fn invocations(
    typed: &TypedTrees,
    context: MachineId,
    authored: arena::RootRows<'_, AuthoredInvocation>,
    parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
) -> Checked<Vec<Invocation>> {
    if authored.is_empty() {
        return Ok(Vec::new());
    }
    let mut targets = Vec::with_capacity(authored.len());
    for invocation in authored {
        let target = match invocation.target {
            AuthoredInvocationTarget::Parameter { ordinal, symbol }
                if symbol.is_valid()
                    && parameters
                        .get(ordinal as usize)
                        .is_some_and(|parameter| parameter.symbol == symbol) =>
            {
                let source = ordinal as usize;
                if parameters[source].relevance != language_core::BindingRelevance::Relevant {
                    return Err(foreign(
                        context,
                        "invocation permission names an erased formal",
                    ));
                }
                let runtime = parameters
                    .slice(0..source)
                    .iter()
                    .filter(|formal| formal.relevance == language_core::BindingRelevance::Relevant)
                    .count();
                let coord = u32::try_from(runtime).map_err(|_| {
                    foreign(context, "invocation runtime parameter coordinate overflow")
                })?;
                if let Some(fields) =
                    typed.finite_family_record_fields_of_type(parameters[source].type_reference)
                {
                    for field in fields {
                        targets.push(Invocation::ProjectedParameter {
                            parameter: coord,
                            path: vec![semantic_vocabulary::InvocationPathSegment::Field(
                                field.as_str().to_owned(),
                            )],
                        });
                    }
                    continue;
                }
                Invocation::Parameter(coord)
            }
            AuthoredInvocationTarget::Parameter { .. } => {
                return Err(foreign(
                    context,
                    "invocation permission has no exact formal origin",
                ));
            }
            AuthoredInvocationTarget::AppliedService(id) => {
                Invocation::Service(service(typed, context, id)?)
            }
            AuthoredInvocationTarget::Service(symbol) if symbol.is_valid() => {
                let id = typed.service_reaches.id_for_symbol(symbol).ok_or_else(|| {
                    foreign(
                        context,
                        "invocation permission has no exact service declaration",
                    )
                })?;
                Invocation::Service(service(typed, context, id)?)
            }
            AuthoredInvocationTarget::Service(_) => {
                return Err(foreign(
                    context,
                    "invocation permission has no exact service declaration",
                ));
            }
            AuthoredInvocationTarget::Undeclared => {
                return Err(crate::reject(
                    context,
                    crate::SourceOrigin::of(invocation.source_span),
                    format!(
                        "`invokes {}` names no parameter and no requirement",
                        invocation.name.as_str()
                    ),
                ));
            }
            AuthoredInvocationTarget::Unresolved => {
                return Err(unavailable(
                    context,
                    "invocation permission has an unresolved target",
                ));
            }
        };
        targets.push(target);
    }
    if targets.len() > 1 {
        targets.sort();
        targets.dedup();
    }
    Ok(targets)
}

/// A source termination guarantee as an envelope. Progress premises are
/// not repeated here: the signature reader publishes them on the lowered
/// contract (`termination_premises`, termination.md "Opaque progress
/// profiles"), and the membership analysis instantiates them at each call
/// from that contract.
pub(in crate::read) fn termination(
    context: MachineId,
    guarantee: &TerminationGuarantee,
) -> Checked<TerminalCallableTermination> {
    let _ = context;
    Ok(match guarantee {
        TerminationGuarantee::NoGuarantee => TerminalCallableTermination::NotGuaranteed,
        TerminationGuarantee::Terminates { .. } => TerminalCallableTermination::Terminates {
            premises: Vec::new(),
        },
    })
}

/// Extract per-cause crash permissions (`[Trap, Abort]`) and termination promise
/// from a static callback requirement signature.
/// - `crashes none` -> `[false, false]`
/// - explicit `crashes Cause` clause(s) -> `[has_trap, has_abort]`
/// - omitted `crashes` (deferred) -> `[true, true]`
pub(crate) fn static_callback_boolean_bounds(
    typed: &TypedTrees,
    signature: &StateSignature,
) -> ([bool; 2], bool) {
    let crashes = match signature.contract_axes.crashes {
        language_core::CrashAxis::Open => [true, true],
        language_core::CrashAxis::Closed(language_core::CrashClauseBound::None) => [false, false],
        language_core::CrashAxis::Closed(language_core::CrashClauseBound::Routes) => {
            let mut authored_trap = false;
            let mut authored_abort = false;
            for contract in typed.signature_contracts.span_or_empty(signature.contracts) {
                if let crate::source_state::signature::SignatureContractKind::Crashes {
                    cause,
                    ..
                } = &contract.kind
                {
                    match cause {
                        crate::source_state::signature::CrashCause::Trap => authored_trap = true,
                        crate::source_state::signature::CrashCause::Abort => authored_abort = true,
                    }
                    if authored_trap && authored_abort {
                        break;
                    }
                }
            }
            [authored_trap, authored_abort]
        }
    };
    let terminates = matches!(
        signature.termination_guarantee,
        TerminationGuarantee::Terminates { .. }
    );
    (crashes, terminates)
}

/// Whether `symbol` or an enclosing machine whose nested state it is authored `terminates`.
pub(crate) fn enclosing_authored_terminates(
    typed: &TypedTrees,
    mut symbol: symbols::SymbolHandle,
) -> bool {
    loop {
        if typed.machine_by_symbol(symbol).is_some_and(|machine| {
            matches!(
                machine.termination_plan.interface,
                TerminationInterface::Published(TerminationGuarantee::Terminates { .. })
            )
        }) {
            return true;
        }
        let parent = typed.symbols.get(symbol).parent;
        if !parent.is_valid() || typed.symbols.get(parent).kind != symbols::SymbolKind::Machine {
            return false;
        }
        symbol = parent;
    }
}

pub(super) fn nested_in_generic_machine(typed: &TypedTrees, symbol: symbols::SymbolHandle) -> bool {
    if typed.symbols.get(symbol).kind != symbols::SymbolKind::Machine {
        return false;
    }
    let mut current = typed.symbols.get(symbol).parent;
    while current.is_valid() && typed.symbols.get(current).kind == symbols::SymbolKind::Machine {
        if typed
            .machine_by_symbol(current)
            .is_some_and(|machine| !typed.machine_type_parameters(machine).is_empty())
        {
            return true;
        }
        current = typed.symbols.get(current).parent;
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_check_tables::RefusalReason;

    #[test]
    fn absent_service_permission_refuses_as_foreign_identity() {
        let typed = TypedTrees::default();
        let err = service(&typed, MachineId::new(1).unwrap(), ServiceReachId(99)).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity);
        assert_eq!(err.detail, "service permission names an absent declaration");
    }

    #[test]
    fn finite_reach_and_invocations_classify_open_stale_undeclared_and_unresolved() {
        let mut typed = TypedTrees::default();
        let id = MachineId::new(1).unwrap();

        // Open service ceiling (NULL row) stays Unsupported.
        let open = finite_reach(&typed, id, ServiceReachRowId::NULL).unwrap_err();
        assert_eq!(open.reason, RefusalReason::Unsupported);

        // Stale out-of-range service row refuses as ForeignIdentity.
        let stale = finite_reach(&typed, id, ServiceReachRowId(99)).unwrap_err();
        assert_eq!(stale.reason, RefusalReason::ForeignIdentity);

        // Cyclic abstract-bound service row refuses as ForeignIdentity.
        let cyclic_row = ServiceReachRowId(typed.service_reach_rows.len().max(1) as u32 + 1);
        let inserted = typed.service_reach_rows.intern_abstract(cyclic_row);
        assert_eq!(inserted, cyclic_row);
        let cyclic = finite_reach(&typed, id, cyclic_row).unwrap_err();
        assert_eq!(cyclic.reason, RefusalReason::ForeignIdentity);
        assert_eq!(cyclic.detail, "callable has a cyclic service ceiling row");

        // Invocations: invalid parameter and invalid service -> ForeignIdentity;
        // Undeclared -> Violation; Unresolved -> Unsupported.
        for (label, target, expected) in [
            (
                "invalid parameter origin",
                AuthoredInvocationTarget::Parameter {
                    ordinal: 0,
                    symbol: symbols::SymbolHandle::invalid(),
                },
                RefusalReason::ForeignIdentity,
            ),
            (
                "invalid service symbol",
                AuthoredInvocationTarget::Service(symbols::SymbolHandle::invalid()),
                RefusalReason::ForeignIdentity,
            ),
            (
                "undeclared target",
                AuthoredInvocationTarget::Undeclared,
                RefusalReason::Violation,
            ),
            (
                "unresolved target",
                AuthoredInvocationTarget::Unresolved,
                RefusalReason::Unsupported,
            ),
        ] {
            let span = typed.signature_invokes.insert_many([AuthoredInvocation {
                name: crate::source_state::name::Identifier::generated("Missing"),
                target,
                source_span: Default::default(),
            }]);
            let empty_params = typed
                .state_parameters
                .span_or_empty(arena::HandleSpan::empty());
            let authored = typed.signature_invokes.span_or_empty(span);
            let err = invocations(&typed, id, authored, empty_params).unwrap_err();
            assert_eq!(err.reason, expected, "{label}: {err:?}");
        }
    }
}
