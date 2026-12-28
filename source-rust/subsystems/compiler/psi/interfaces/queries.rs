// Indexed lookup helpers on `Psi` for callbacks, calling ABIs, services, and installation-bound reach requirements.

use crate::*;
use semantic_vocabulary::ServiceId;

// :DenseIdProbe — Published interface rosters are sorted by ID and usually densely
// numbered starting from 0, 1, or `first.id`. We check endpoints first, probe the
// expected direct slot in O(1), and only binary-search `1..last_index` when IDs
// have gaps.
enum UniqueLookup<'a, T> {
    Missing,
    Unique(&'a T),
    Ambiguous,
}

fn find_callback_in_slice(
    callbacks: &[crate::TerminalCallbackApplication],
    index: u32,
) -> UniqueLookup<'_, crate::TerminalCallbackApplication> {
    let Some(first) = callbacks.first() else {
        return UniqueLookup::Missing;
    };
    if index < first.application_index {
        return UniqueLookup::Missing;
    }
    let last_index = callbacks.len() - 1;
    let last = &callbacks[last_index];
    if index > last.application_index {
        return UniqueLookup::Missing;
    }
    let position = if index == first.application_index {
        0
    } else if index == last.application_index {
        last_index
    } else if last_index <= 1 {
        return UniqueLookup::Missing;
    } else if let Some(row) = callbacks.get(index as usize)
        && row.application_index == index
    {
        index as usize
    } else if let Ok(offset) = usize::try_from(index - first.application_index)
        && let Some(row) = callbacks.get(offset)
        && row.application_index == index
    {
        offset
    } else {
        let Ok(offset) =
            callbacks[1..last_index].binary_search_by_key(&index, |row| row.application_index)
        else {
            return UniqueLookup::Missing;
        };
        1 + offset
    };
    if (position != 0 && callbacks[position - 1].application_index == index)
        || callbacks
            .get(position + 1)
            .is_some_and(|row| row.application_index == index)
    {
        return UniqueLookup::Ambiguous;
    }
    UniqueLookup::Unique(&callbacks[position])
}

impl Psi {
    pub fn callback_application(&self, index: u32) -> Option<&crate::TerminalCallbackApplication> {
        let mut matched =
            match find_callback_in_slice(&self.interfaces.callback_applications, index) {
                UniqueLookup::Missing => None,
                UniqueLookup::Unique(row) => Some(row),
                UniqueLookup::Ambiguous => return None,
            };
        for registration in &self.interfaces.installed_interrupt_registrations {
            match find_callback_in_slice(&registration.callbacks, index) {
                UniqueLookup::Missing => {}
                UniqueLookup::Unique(row) => {
                    if matched.replace(row).is_some() {
                        return None;
                    }
                }
                UniqueLookup::Ambiguous => return None,
            }
        }
        matched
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
        let signatures = &self.interfaces.calling_signatures;
        let first = signatures.first().ok_or_else(|| missing.to_owned())?;
        if boundary < first.boundary {
            return Err(missing.into());
        }
        let last_index = signatures.len() - 1;
        let last = &signatures[last_index];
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
            && signatures
                .get(slot)
                .is_some_and(|row| row.boundary == boundary)
        {
            slot
        } else {
            1 + signatures[1..last_index]
                .binary_search_by_key(&boundary, |row| row.boundary)
                .map_err(|_| missing.to_owned())?
        };
        // Even in a sorted roster, duplicate boundary entries could sit adjacent to
        // the matched slot; reject them so every boundary maps to one ABI.
        if (position != 0 && signatures[position - 1].boundary == boundary)
            || signatures
                .get(position + 1)
                .is_some_and(|row| row.boundary == boundary)
        {
            return Err(missing.into());
        }
        let declaration = &signatures[position];
        self.calling_abi_signature(
            *declaration
                .application
                .as_ref()
                .map_err(ToString::to_string)?,
        )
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
        let last_index = signatures.len() - 1;
        let last = &signatures[last_index];
        if id > last.id {
            return None;
        }
        let position = if id == first.id {
            0
        } else if id == last.id {
            last_index
        } else if last_index <= 1 {
            return None;
        } else if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && signatures.get(slot).is_some_and(|row| row.id == id)
        {
            slot
        } else if let Some(offset) = id
            .get()
            .checked_sub(first.id.get())
            .and_then(|value| usize::try_from(value).ok())
            && signatures.get(offset).is_some_and(|row| row.id == id)
        {
            offset
        } else {
            1 + signatures[1..last_index]
                .binary_search_by_key(&id, |row| row.id)
                .ok()?
        };
        if (position != 0 && signatures[position - 1].id == id)
            || signatures.get(position + 1).is_some_and(|row| row.id == id)
        {
            return None;
        }
        Some(&signatures[position])
    }

    pub fn service(&self, id: ServiceId) -> Option<&ServiceDeclaration> {
        let services = &self.interfaces.services;
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && let Some(service) = services.get(slot)
            && service.id == id
        {
            if (slot != 0 && services[slot - 1].id == id)
                || services.get(slot + 1).is_some_and(|row| row.id == id)
            {
                return None;
            }
            if slot == 0 || services[slot - 1].id < id {
                return Some(service);
            }
        }
        let position = crate::position_by_identity(services, id, |service| service.id)?;
        if (position != 0 && services[position - 1].id == id)
            || services.get(position + 1).is_some_and(|row| row.id == id)
        {
            return None;
        }
        Some(&services[position])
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{CallingSignatureId, MachineId, OperationId};

    fn sample_callback(application_index: u32) -> crate::TerminalCallbackApplication {
        crate::TerminalCallbackApplication {
            application_index,
            registrar_machine: MachineId::new(1).unwrap(),
            registrar: OperationId::new(1).unwrap(),
            static_machine_ordinal: 0,
            requirement: "req".into(),
            calling_owner_application: "owner".into(),
            boundary: None,
            published_contract: [1; 32],
            entry_admitted: true,
            body: crate::CheckedMachineDeclaration {
                crypto_round: None,
                machine: crate::NominalDeclarationIdentity::new(
                    crate::TerminalIdentityIndex::ABSENT,
                ),
                state: crate::NominalDeclarationIdentity::new(crate::TerminalIdentityIndex::ABSENT),
                semantic_declaration: crate::TerminalIdentityIndex::ABSENT,
                parameter_types: Vec::new(),
                callable: crate::TerminalIdentityIndex::ABSENT,
                result_type: crate::TerminalIdentityIndex::ABSENT,
                contract: [1; 32],
                published_may_suspend: false,
                published_may_block: false,
                specialization: None,
            },
        }
    }

    fn sample_calling_abi(raw_id: u64) -> crate::CallingAbiDeclaration {
        crate::CallingAbiDeclaration {
            id: CallingSignatureId::new(raw_id).unwrap(),
            requirement_identity: crate::TerminalIdentityIndex::ABSENT,
            declaring_application: crate::TerminalIdentityIndex::ABSENT,
            operands: Vec::new(),
            formals: Vec::new(),
            default_eligible: false,
            physical_owner: Err("unused".into()),
            storage: Err("unused".into()),
        }
    }

    #[test]
    fn duplicate_callbacks_calling_abis_and_services_are_rejected() {
        let mut module = Psi::declarations();
        module.interfaces.callback_applications = vec![sample_callback(0), sample_callback(1)];
        assert!(module.callback_application(0).is_some());
        assert!(module.callback_application(1).is_some());

        module.interfaces.callback_applications = vec![sample_callback(0), sample_callback(0)];
        assert!(module.callback_application(0).is_none());

        let sig1 = CallingSignatureId::new(1).unwrap();
        let sig2 = CallingSignatureId::new(2).unwrap();
        module.interfaces.calling_abi_signatures =
            vec![sample_calling_abi(1), sample_calling_abi(2)];
        assert!(module.calling_abi_signature(sig1).is_some());
        assert!(module.calling_abi_signature(sig2).is_some());

        module.interfaces.calling_abi_signatures =
            vec![sample_calling_abi(1), sample_calling_abi(1)];
        assert!(module.calling_abi_signature(sig1).is_none());

        let svc1 = ServiceId::new(1).unwrap();
        let row = ServiceDeclaration {
            id: svc1,
            identity: crate::TerminalIdentityIndex::ABSENT,
            parents: Vec::new(),
        };
        module.interfaces.services = vec![row.clone()];
        assert!(module.service(svc1).is_some());

        module.interfaces.services = vec![row.clone(), row];
        assert!(module.service(svc1).is_none());
    }
}
