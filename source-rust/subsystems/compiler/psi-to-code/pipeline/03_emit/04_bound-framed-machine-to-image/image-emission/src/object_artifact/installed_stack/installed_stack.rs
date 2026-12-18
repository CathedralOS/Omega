// We derive and verify interrupt-handler stack requirements for compiler-private
// bodies installed into an `ObjectArtifact`:
// - `installed_interrupt_stack_requirement` combines a private body's finite
//   stack demand (no hosted foreign calls allowed), its admitted arrival bridge's
//   frame + call-stack bias, and its `faults::derive` fault-exclusion premises.
// - `validate_installed_stack_requirements` runs during private-object
//   composition: for every interrupt scope in the root or any private body's
//   installation authority, it recomposes arrival demand via
//   `installation_admission::arrival::compose` and requires exact equality with
//   the authority's pre-admitted stack guards.
// - `root_reserve` and `require_installed_root_provision` tie interrupt arrivals
//   that borrow the application's physical entry stack back to a bound
//   `PhysicalEntryBinding` so bare-metal images reserve enough root stack.
//
// Scope boundary: per-instruction architectural fault-surface analysis lives in
// `faults.rs`, and ordinary non-interrupt callback stack derivation lives in
// `super::stack_demand`.

use crate::{FunctionFragmentObjectArtifactError as Error, PrivateFunctionObject};
use installation_conditions::InstalledInterruptStackRequirement;
mod faults;

impl From<installation_admission::arrival::ArrivalCompositionError> for Error {
    fn from(error: installation_admission::arrival::ArrivalCompositionError) -> Self {
        match error {
            installation_admission::arrival::ArrivalCompositionError::Mismatch(reason) => {
                Self::Mismatch(reason)
            }
            installation_admission::arrival::ArrivalCompositionError::Overflow => Self::Overflow,
        }
    }
}

pub fn installed_interrupt_stack_requirement(
    private: &PrivateFunctionObject,
    installation_machine: semantic_vocabulary::MachineId,
    operation: semantic_vocabulary::OperationId,
) -> Result<InstalledInterruptStackRequirement, Error> {
    let placement_index =
        private
            .identity
            .callback_thunk_placement_index()
            .ok_or(Error::Mismatch(
                "installed stack demand has no private placement",
            ))?;
    if function_identity::MachineFunctionIdentity::callback_thunk(
        private.body.psi(),
        placement_index,
    ) != Some(private.identity)
        || private.body.composition_source.is_some()
        || private.body.physical_entry.is_some()
    {
        return Err(Error::Mismatch(
            "installed stack demand changed its original private body",
        ));
    }
    let bridge = private
        .entry_bridge
        .as_ref()
        .filter(|bridge| bridge.installed_interrupt().is_some())
        .ok_or(Error::Mismatch(
            "installed stack demand has no admitted arrival bridge",
        ))?;
    let body = super::stack_demand::derive_body_stack_demand(&private.body, private.body.entry())
        .map_err(Error::PrivateFunctions)?;
    let requirement = InstalledInterruptStackRequirement {
        installation_machine,
        arrival: None,
        fault_exclusion: faults::derive(&private.body)?,
        psi: private.body.psi(),
        target: private.body.target(),
        operation,
        placement_index,
        entry: private.body.entry(),
        entry_plan: bridge
            .installed_interrupt()
            .ok_or(Error::Mismatch("installed entry plan is missing"))?,
        body_bytes: body.ceiling_bytes().ok_or(Error::Mismatch(
            "installed stack requires a finite demand without hosted foreign calls",
        ))?,
        bridge_bytes: bridge.frame_bytes(),
        call_stack_bias: bridge.call_stack_bias(),
        alignment: body
            .stack_alignment()
            .max(u32::from(bridge.request().internal.stack_alignment)),
    };
    requirement.required_bytes().ok_or(Error::Overflow)?;
    Ok(requirement)
}

pub(crate) fn validate_installed_stack_requirements(
    root: &crate::ObjectArtifact,
    private_objects: &[PrivateFunctionObject],
) -> Result<(), Error> {
    let key = |identity: function_identity::MachineFunctionIdentity| {
        (
            identity.caller().vocabulary_marker.get(),
            *identity.caller().program_fingerprint.as_bytes(),
            identity.callback_thunk_placement_index(),
        )
    };
    // Avoid allocating a sorted index when callers already pass private objects
    // in strictly increasing `(vocabulary_marker, fingerprint, placement_index)` order.
    let objects: Option<Vec<&PrivateFunctionObject>> = if private_objects
        .windows(2)
        .all(|pair| key(pair[0].identity) < key(pair[1].identity))
    {
        None
    } else {
        let mut ordered: Vec<_> = private_objects.iter().collect();
        if !ordered.is_sorted_by_key(|row| key(row.identity)) {
            ordered.sort_unstable_by_key(|row| key(row.identity));
        }
        if ordered
            .windows(2)
            .any(|pair| key(pair[0].identity) == key(pair[1].identity))
        {
            return Err(Error::Mismatch("final private identity is duplicated"));
        }
        Some(ordered)
    };
    let mut actual_requirements = Vec::new();
    let mut entries = Vec::new();
    for body in std::iter::once(root).chain(private_objects.iter().map(|row| row.body.as_ref())) {
        let authority = body.emission_input.installation_authority();
        let expected_requirements = authority.installed_stack_requirements();
        if expected_requirements.is_empty() {
            continue;
        }
        actual_requirements.clear();
        actual_requirements.reserve(expected_requirements.len());
        for expected in expected_requirements {
            let identity = function_identity::MachineFunctionIdentity::callback_thunk(
                expected.psi,
                expected.placement_index,
            )
            .ok_or(Error::Mismatch(
                "installed stack requirement has invalid private identity",
            ))?;
            let private = match objects.as_deref() {
                None => private_objects
                    .binary_search_by_key(&key(identity), |row| key(row.identity))
                    .ok()
                    .and_then(|position| private_objects.get(position)),
                Some(ordered) => ordered
                    .binary_search_by_key(&key(identity), |row| key(row.identity))
                    .ok()
                    .and_then(|position| ordered.get(position))
                    .copied(),
            }
            .ok_or(Error::Mismatch(
                "installed stack guard has no final private body",
            ))?;
            actual_requirements.push(installed_interrupt_stack_requirement(
                private,
                expected.installation_machine,
                expected.operation,
            )?);
        }
        for scope in authority.installed_interrupts().scopes() {
            let first = actual_requirements.partition_point(|row| {
                (row.installation_machine, row.operation) < (scope.machine(), scope.operation())
            });
            let last = first
                + actual_requirements[first..].partition_point(|row| {
                    (row.installation_machine, row.operation)
                        <= (scope.machine(), scope.operation())
                });
            if first == last {
                continue;
            }
            entries.clear();
            entries.extend(
                authority
                    .installed_interrupts()
                    .entries()
                    .iter()
                    .filter(|entry| {
                        entry.machine == scope.machine() && entry.operation == scope.operation()
                    }),
            );
            let proposed_root = expected_requirements[first]
                .arrival
                .as_ref()
                .map(|arrival| arrival.physical_entry);
            if proposed_root
                .is_some_and(|entry| !std::ptr::eq(body, root) || entry.adapter != root.entry())
            {
                return Err(Error::Mismatch(
                    "private installation cannot borrow the application's physical entry stack",
                ));
            }
            installation_admission::arrival::compose(
                scope,
                &entries,
                &mut actual_requirements[first..last],
                proposed_root,
            )?;
        }
        if actual_requirements != expected_requirements {
            return Err(Error::Mismatch(
                "installed stack guard differs from final body and complete arrival demand",
            ));
        }
    }
    Ok(())
}

pub(crate) fn root_reserve(
    artifact: &crate::ObjectArtifact,
    root: installation_conditions::InstalledPhysicalStackRoot,
) -> Result<u64, Error> {
    if artifact.entry() != root.adapter {
        return Err(Error::Mismatch(
            "installed root stack has a different physical adapter",
        ));
    }
    let source = artifact.composition_source.as_deref().unwrap_or(artifact);
    let mut reserve = 0;
    for body in std::iter::once(source).chain(
        artifact
            .private_functions
            .iter()
            .map(|entry| entry.body.as_ref()),
    ) {
        for requirement in body
            .emission_input
            .installation_authority()
            .installed_stack_requirements()
        {
            let Some(arrival) = &requirement.arrival else {
                continue;
            };
            let expected = arrival.physical_entry;
            if expected != root
                || !std::ptr::eq(body, source)
                || requirement.psi != artifact.psi()
                || requirement.target != artifact.target()
            {
                return Err(Error::Mismatch(
                    "arrival root demand differs from the actual physical entry binding",
                ));
            }
            reserve = reserve.max(arrival.root_reserve_bytes);
        }
    }
    Ok(reserve)
}

pub(crate) fn requires_root_provision(artifact: &crate::ObjectArtifact) -> bool {
    let source = artifact.composition_source.as_deref().unwrap_or(artifact);
    std::iter::once(source)
        .chain(
            artifact
                .private_functions
                .iter()
                .map(|entry| entry.body.as_ref()),
        )
        .any(|body| {
            body.emission_input
                .installation_authority()
                .installed_stack_requirements()
                .iter()
                .any(|row| row.arrival.is_some())
        })
}

pub fn require_installed_root_provision(artifact: &crate::ObjectArtifact) -> Result<(), Error> {
    if requires_root_provision(artifact) && artifact.physical_entry_binding().is_none() {
        return Err(Error::Mismatch(
            "interrupt installation has no matching physical-entry stack provision",
        ));
    }
    Ok(())
}
