// Bind the callable transport using the entry ABI and the CPU effects measured
// by frame planning. Explicit CPU observation independently checks encoded
// effects. A bridge must match its request and complete effects. Identity
// transport needs only the checked complete effects.
//
// Execution domains stay strictly separated here: a privileged installed body cannot be bound
// as an ordinary callable entry, and an installed private entry must keep its retained
// callback identity, inbound plan, and ordinals unchanged.

mod body_footprint;

pub use body_footprint::NativeBodyCpuState;

use std::sync::Arc;

use crate::{FunctionFragmentObjectArtifactError as Error, ObjectArtifact, PrivateFunctionObject};
use calling_conventions::BoundaryEntryPlan;
use function_identity::MachineFunctionIdentity;
use physical_recipes::native_entry_bridge::InstalledInterruptEntryPlan;

pub fn observe_native_body_cpu_state(
    body: &ObjectArtifact,
    preemption: calling_conventions::Preemption,
) -> Result<NativeBodyCpuState, Error> {
    body_footprint::collect(
        body.composition_source.as_deref().unwrap_or(body),
        preemption,
    )
}

use physical_recipes::callable_entry::{CallableEntryPlan, plan_callable_entry};
pub(crate) fn validate_callable_transport(
    body: &ObjectArtifact,
    transport: &published_object::CallableEntryTransport,
) -> Result<(), Error> {
    if transport.context().psi != body.psi() || transport.context().entry != body.entry() {
        return Err(Error::Mismatch(
            "callable entry transport belongs to another body, ABI or state promise",
        ));
    }
    check_entry_contract(
        body,
        &transport.context().inbound,
        &transport.context().ordinals,
        None,
        transport.bridge(),
        &transport.context().effects,
    )
}

pub fn bind_private_function_entry(
    encoded: published_object::PrivateEntryObject,
    body: Arc<ObjectArtifact>,
) -> Result<PrivateFunctionObject, Error> {
    let (identity, transport) = encoded.into_parts();
    let (context, bridge) = transport.into_parts();
    if body.psi() != context.psi || body.entry() != context.entry {
        return Err(Error::Mismatch(
            "private entry plan belongs to another body",
        ));
    }
    Ok(PrivateFunctionObject {
        identity,
        body,
        entry_bridge: bridge,
        entry_effects: context.effects,
        inbound: context.inbound,
        inbound_ordinals: context.ordinals,
    })
}

fn check_entry_contract(
    body: &ObjectArtifact,
    inbound: &BoundaryEntryPlan,
    ordinals: &[u32],
    installed: Option<(MachineFunctionIdentity, InstalledInterruptEntryPlan)>,
    bridge: Option<&published_object::NativeEntryBridge>,
    effects: &calling_conventions::StateEffectsEvidence,
) -> Result<(), Error> {
    if let Some((identity, _)) = installed {
        let execution = body.installed_entry_execution().ok_or(Error::Mismatch(
            "installed private entry has no retained execution domain",
        ))?;
        if execution.entry().callback_function != identity
            || execution.entry().entry().inbound() != inbound
            || execution.entry().entry().inbound_ordinals() != ordinals
        {
            return Err(Error::Mismatch(
                "installed private entry changed its execution domain",
            ));
        }
    } else if body.installed_entry_execution().is_some() {
        return Err(Error::Mismatch(
            "a privileged installed body cannot become an ordinary callable entry",
        ));
    }
    let CallableEntryPlan {
        request,
        is_identity_transport,
    } = entry_plan(body, inbound, ordinals.iter().copied())?;
    let needs_bridge = installed.is_some() || !is_identity_transport;
    match bridge {
        Some(bridge)
            if needs_bridge
                && bridge.installed_interrupt() == installed.map(|(_, plan)| plan)
                && bridge.complete_effects() == effects
                && bridge.request() == &request =>
        {
            crate::published_entry_bytes::verify_entry_bridge_bytes(bridge, bridge.bytes())
                .map_err(Error::NativeEntryBridge)
        }
        None if !needs_bridge
            && &request
                .checked_complete_effects(&calling_conventions::StateEffectsEvidence::empty())
                .map_err(Error::NativeEntryBridge)?
                == effects =>
        {
            Ok(())
        }
        _ => Err(Error::Mismatch(
            "callable entry transport belongs to another body, ABI or state promise",
        )),
    }
}

pub(crate) fn entry_plan(
    body: &ObjectArtifact,
    inbound: &BoundaryEntryPlan,
    inbound_ordinals: impl Iterator<Item = u32>,
) -> Result<CallableEntryPlan, Error> {
    let abi = body
        .physical_facts()
        .contracts
        .function_abi(body.entry)
        .ok_or(Error::Mismatch("callable body entry plan missing"))?;
    plan_callable_entry(
        body.target,
        abi,
        body.physical_facts()
            .entry_cpu
            .require(body.entry, inbound.state.preemption)
            .map_err(|detail| Error::PhysicalSourceObservation(detail.into()))?
            .effects()
            .clone(),
        inbound,
        inbound_ordinals,
    )
    .map_err(|error| match error {
        physical_recipes::callable_entry::EntryRequestError::Mismatch(reason) => {
            Error::Mismatch(reason)
        }
        physical_recipes::callable_entry::EntryRequestError::Unsupported(reason) => {
            Error::Unsupported(reason)
        }
        physical_recipes::callable_entry::EntryRequestError::Overflow => Error::Overflow,
    })
}

pub(crate) fn validate_entry_transport(
    private: &crate::ObjectCompilerPrivateFunction,
) -> Result<(), Error> {
    let installed = private
        .entry_bridge
        .as_ref()
        .and_then(|bridge| bridge.installed_interrupt());
    check_entry_contract(
        &private.body,
        &private.inbound,
        &private.inbound_ordinals,
        installed.map(|plan| (private.identity, plan)),
        private.entry_bridge.as_ref(),
        &private.entry_effects,
    )
}

/// Verify and attach inbound ABI transports for foreign shared-library exports
/// (`Build::export_native` functions and exported data `PrivateCallbackSlot`
/// callbacks). Each entry's target ABI, parameter permutation, bridge bytes,
/// and machine-state effects are verified against the published `ObjectArtifact`.
pub fn bind_foreign_export_entries(
    body: &mut ObjectArtifact,
    entries: &[published_object::CallableEntryTransport],
) -> Result<(), Error> {
    if entries.is_empty() {
        return Ok(());
    }
    if body.installed_entry_execution().is_some() {
        return Err(Error::Mismatch(
            "a privileged installed body cannot bind foreign shared-library exports",
        ));
    }
    let mut validated: Vec<published_object::CallableEntryTransport> =
        Vec::with_capacity(entries.len());
    for transport in entries {
        let context = transport.context();
        if context.psi != body.psi() {
            return Err(Error::Mismatch(
                "foreign export entry transport belongs to another program",
            ));
        }
        let machine = context.entry;
        if !body
            .functions
            .iter()
            .any(|function| function.machine == machine)
        {
            return Err(Error::Mismatch(
                "foreign export entry transport names a machine absent from the object",
            ));
        }
        let abi = body
            .physical_facts()
            .contracts
            .function_abi(machine)
            .ok_or(Error::Mismatch("foreign export entry ABI missing"))?;
        let footprint = match transport.bridge() {
            Some(bridge) => bridge
                .request()
                .body_footprint
                .clone()
                .ok_or(Error::Mismatch("foreign export bridge lost its footprint"))?,
            None => context.effects.clone(),
        };
        let CallableEntryPlan {
            request,
            is_identity_transport,
        } = plan_callable_entry(
            body.target,
            abi,
            footprint,
            &context.inbound,
            context.ordinals.iter().copied(),
        )
        .map_err(|error| match error {
            physical_recipes::callable_entry::EntryRequestError::Mismatch(reason) => {
                Error::Mismatch(reason)
            }
            physical_recipes::callable_entry::EntryRequestError::Unsupported(reason) => {
                Error::Unsupported(reason)
            }
            physical_recipes::callable_entry::EntryRequestError::Overflow => Error::Overflow,
        })?;
        match transport.bridge() {
            Some(bridge) => {
                if bridge.installed_interrupt().is_some()
                    || bridge.complete_effects() != &context.effects
                    || bridge.request() != &request
                {
                    return Err(Error::Mismatch(
                        "foreign export entry bridge belongs to another body, ABI, or state promise",
                    ));
                }
                crate::published_entry_bytes::verify_entry_bridge_bytes(bridge, bridge.bytes())
                    .map_err(Error::NativeEntryBridge)?;
            }
            None => {
                if !is_identity_transport
                    || request
                        .checked_complete_effects(
                            &calling_conventions::StateEffectsEvidence::empty(),
                        )
                        .map_err(Error::NativeEntryBridge)?
                        != context.effects
                {
                    return Err(Error::Mismatch(
                        "foreign export entry transport requires an ABI adapter bridge",
                    ));
                }
            }
        }
        validated.push(transport.clone());
    }
    if validated.len() > 1 {
        validated.sort_by_key(|transport| transport.context().entry);
        if validated
            .windows(2)
            .any(|pair| pair[0].context().entry == pair[1].context().entry)
        {
            return Err(Error::Mismatch(
                "foreign export entry transports duplicate an exported machine",
            ));
        }
    }
    body.foreign_export_entries = validated.into();
    Ok(())
}
