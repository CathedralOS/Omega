// Indexed lookup helpers on `Psi` for callbacks, calling ABIs, services, and installation-bound reach requirements.

use crate::*;
use semantic_vocabulary::ServiceId;

// :DenseIdProbe — Published interface rosters are sorted by ID and usually densely
// numbered starting from 0, 1, or `first.id`. We check endpoints first, probe the
// expected direct slot in O(1), and only binary-search `1..last_index` when IDs
// have gaps.
fn find_callback_in_slice(
    callbacks: &[crate::TerminalCallbackApplication],
    index: u32,
) -> Option<&crate::TerminalCallbackApplication> {
    let first = callbacks.first()?;
    if index < first.application_index {
        return None;
    }
    if index == first.application_index {
        return Some(first);
    }
    let last_index = callbacks.len() - 1;
    let last = &callbacks[last_index];
    if index > last.application_index {
        return None;
    }
    if index == last.application_index {
        return Some(last);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(row) = callbacks.get(index as usize)
        && row.application_index == index
    {
        return Some(row);
    }
    if let Ok(offset) = usize::try_from(index - first.application_index)
        && let Some(row) = callbacks.get(offset)
        && row.application_index == index
    {
        return Some(row);
    }
    callbacks[1..last_index]
        .binary_search_by_key(&index, |row| row.application_index)
        .ok()
        .map(|offset| &callbacks[1 + offset])
}

impl Psi {
    pub fn callback_application(&self, index: u32) -> Option<&crate::TerminalCallbackApplication> {
        find_callback_in_slice(&self.interfaces.callback_applications, index).or_else(|| {
            self.interfaces
                .installed_interrupt_registrations
                .iter()
                .find_map(|registration| find_callback_in_slice(&registration.callbacks, index))
        })
    }

    /// Resolve the declaration instance attached to this boundary, rather than
    /// looking up its template by name. Closed calls can share a template while
    /// retaining different ordered static arguments.
    pub fn boundary_calling_abi(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Result<&crate::CallingAbiDeclaration, String> {
        // Source publication sorts this roster; the receiving foundation check
        // requires increasing boundary IDs. Reuse that order for each demand.
        // :DenseIdProbe
        let missing = "boundary has no unique Terminal calling declaration";
        let sigs = &self.interfaces.calling_signatures;
        let first = sigs.first().ok_or_else(|| missing.to_owned())?;
        if boundary < first.boundary {
            return Err(missing.into());
        }
        let last_index = sigs.len() - 1;
        let last = &sigs[last_index];
        if boundary > last.boundary {
            return Err(missing.into());
        }
        let position = if boundary == first.boundary {
            0
        } else if boundary == last.boundary {
            last_index
        } else if last_index <= 1 {
            return Err(missing.into());
        } else if let Some(slot) = boundary
            .get()
            .checked_sub(1)
            .and_then(|slot| usize::try_from(slot).ok())
            && sigs.get(slot).is_some_and(|row| row.boundary == boundary)
        {
            slot
        } else {
            1 + sigs[1..last_index]
                .binary_search_by_key(&boundary, |row| row.boundary)
                .map_err(|_| missing.to_owned())?
        };
        // Even in a sorted roster, duplicate boundary entries could sit adjacent to
        // the matched slot; reject them so every boundary maps to one ABI.
        if (position != 0 && sigs[position - 1].boundary == boundary)
            || sigs
                .get(position + 1)
                .is_some_and(|row| row.boundary == boundary)
        {
            return Err(missing.into());
        }
        let declaration = &sigs[position];
        self.calling_abi_signature(*declaration.application.as_ref().map_err(Clone::clone)?)
            .ok_or_else(|| "boundary lost its exact declaration ABI".into())
    }

    pub fn calling_abi_identity(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Result<semantic_vocabulary::CallingAbiIdentity, String> {
        self.boundary_calling_abi(boundary)?
            .identity(&self.identities)
    }

    // :DenseIdProbe
    pub fn calling_abi_signature(
        &self,
        id: semantic_vocabulary::CallingSignatureId,
    ) -> Option<&crate::CallingAbiDeclaration> {
        let signatures = &self.interfaces.calling_abi_signatures;
        let first = signatures.first()?;
        if id < first.id {
            return None;
        }
        if id == first.id {
            return Some(first);
        }
        let last_index = signatures.len() - 1;
        let last = &signatures[last_index];
        if id > last.id {
            return None;
        }
        if id == last.id {
            return Some(last);
        }
        if last_index <= 1 {
            return None;
        }
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && let Some(row) = signatures.get(slot)
            && row.id == id
        {
            return Some(row);
        }
        if let Some(offset) = id
            .get()
            .checked_sub(first.id.get())
            .and_then(|value| usize::try_from(value).ok())
            && let Some(row) = signatures.get(offset)
            && row.id == id
        {
            return Some(row);
        }
        signatures[1..last_index]
            .binary_search_by_key(&id, |row| row.id)
            .ok()
            .map(|offset| &signatures[1 + offset])
    }

    pub fn service(&self, id: ServiceId) -> Option<&ServiceDeclaration> {
        let services = &self.interfaces.services;
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && let Some(service) = services.get(slot)
            && service.id == id
            && (slot == 0 || services[slot - 1].id < id)
        {
            return Some(service);
        }
        crate::find_by_identity(services, id, |service| service.id)
    }

    pub fn boundary_machine(
        &self,
        id: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<&BoundaryMachineDeclaration> {
        find_boundary_machine(&self.interfaces.boundary_machines, id)
    }

    /// Exact requirements whose selected service rows remain to be supplied.
    /// Keep the declaration's bound distinct from an ordinary pinned row.
    pub fn installation_reach_requirements(&self) -> Vec<semantic_vocabulary::BoundaryMachineId> {
        self.interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| boundary.service_reach_is_installation_bound)
            .map(|boundary| boundary.id)
            .collect()
    }
}
