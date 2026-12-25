// Support module binding a target ProgramStorageEntry slot to its service schema and optional physical arrival contract.

use crate::ProgramEntryPhysicalContractPlan;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramStorageEntryDiagnostic(pub std::sync::Arc<str>);

diagnostics::string_diagnostic!(ProgramStorageEntryDiagnostic);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProgramStorageEntryPlan {
    target_slot: target::ProgramEntrySlotDeclaration,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    schema: build_providers::plans::ServiceSchema,
    physical_contract: Option<ProgramEntryPhysicalContractPlan>,
    identities: terminal_psi::TerminalIdentityTable,
}

impl SelectedProgramStorageEntryPlan {
    pub fn from_target_slot(
        slot: target::ProgramEntrySlotDeclaration,
        schema: build_providers::plans::ServiceSchema,
        requirement_identity: String,
    ) -> Result<Self, ProgramStorageEntryDiagnostic> {
        let semantic_vocabulary::RequirementName {
            owner: expected_owner,
            method: expected_method,
        } = semantic_vocabulary::RequirementName::parse(slot.semantic_arrival_requirement)
            .ok_or_else(|| {
                ProgramStorageEntryDiagnostic(
                    "target entry slot has no qualified semantic arrival requirement".into(),
                )
            })?;
        if !slot.owner.recognizes_entry_slot(slot) {
            return Err(ProgramStorageEntryDiagnostic(
                format!(
                    "target root slot `{}::{}` does not declare the exact program-storage entry contract",
                    slot.owner.root_slot_owner_name(),
                    slot.slot_name
                )
                .into(),
            ));
        }
        let Some(boundary_schema) = slot.boundary_schema else {
            return Err(ProgramStorageEntryDiagnostic(
                format!(
                    "target root slot `{}::{}` has no source boundary schema",
                    slot.owner.root_slot_owner_name(),
                    slot.slot_name
                )
                .into(),
            ));
        };
        if schema.identity_text(schema.declaration.trait_name) != boundary_schema {
            return Err(ProgramStorageEntryDiagnostic(
                format!(
                    "target root slot `{}::{}` requires boundary schema `{boundary_schema}`, not `{}`",
                    slot.owner.root_slot_owner_name(),
                    slot.slot_name,
                    schema.identity_text(schema.declaration.trait_name)
                )
                .into(),
            ));
        }
        if requirement_identity.is_empty() {
            return Err(ProgramStorageEntryDiagnostic(
                "target program-storage entry has no exact arrival requirement identity".into(),
            ));
        }
        let target_id = schema.declaration.identities.id_at(&requirement_identity);
        let mut matched_method = None;
        let mut match_count = 0usize;
        if let Some(target_id) = target_id {
            for method in &schema.declaration.methods {
                if method.requirement_identity == target_id {
                    matched_method = Some(method);
                    match_count += 1;
                }
            }
        }
        let Some(method) = matched_method.filter(|_| match_count == 1) else {
            return Err(ProgramStorageEntryDiagnostic(
                format!(
                    "target program-storage entry schema retains {match_count} copies of exact arrival requirement `{requirement_identity}`",
                )
                .into(),
            ));
        };
        if &*method.requirement_owner != expected_owner || &*method.name != expected_method {
            return Err(ProgramStorageEntryDiagnostic(
                format!(
                    "target program-storage arrival requirement `{requirement_identity}` drifted from `{expected_owner}::{expected_method}`",
                )
                .into(),
            ));
        }

        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let requirement_identity = identities.intern(&requirement_identity);
        Ok(Self {
            target_slot: slot,
            requirement_identity,
            schema,
            physical_contract: None,
            identities: identities.build(),
        })
    }

    pub const fn identities(&self) -> &terminal_psi::TerminalIdentityTable {
        &self.identities
    }

    pub fn with_physical_contract(
        mut self,
        physical_contract: ProgramEntryPhysicalContractPlan,
    ) -> Result<Self, ProgramStorageEntryDiagnostic> {
        if physical_contract.target_slot() != self.target_slot {
            return Err(ProgramStorageEntryDiagnostic(
                "physical entry contract belongs to a different target slot".into(),
            ));
        }
        if self.physical_contract.is_some() {
            return Err(ProgramStorageEntryDiagnostic(
                "selected program-storage entry already has a physical contract".into(),
            ));
        }
        self.physical_contract = Some(physical_contract);
        Ok(self)
    }

    pub const fn target_slot(&self) -> target::ProgramEntrySlotDeclaration {
        self.target_slot
    }

    pub const fn schema(&self) -> &build_providers::plans::ServiceSchema {
        &self.schema
    }

    pub const fn requirement_identity(&self) -> terminal_psi::TerminalIdentityIndex {
        self.requirement_identity
    }

    pub const fn physical_contract(&self) -> Option<&ProgramEntryPhysicalContractPlan> {
        self.physical_contract.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use build_providers::plans::{ServiceMethod, ServiceSchema};

    #[test]
    fn storage_entry_interns_the_selected_requirement_and_refuses_a_missing_method() {
        let slot = target::TargetProfile::WindowsX64.program_entry_slot();
        let mut schema = ServiceSchema::default();
        let declaration = std::sync::Arc::make_mut(&mut schema.declaration);
        declaration.identities.intern("unrelated identity");
        declaration.trait_name = declaration.identities.intern(slot.boundary_schema.unwrap());
        let requirement = "HostedProgramEntry::enter";
        let source_identity = declaration.identities.intern(requirement);
        declaration.methods.push(ServiceMethod {
            name: "enter".into(),
            requirement_owner: "HostedProgramEntry".into(),
            requirement_identity: source_identity,
            ..Default::default()
        });
        let plan = SelectedProgramStorageEntryPlan::from_target_slot(
            slot,
            schema.clone(),
            requirement.into(),
        )
        .unwrap();
        assert_eq!(
            plan.identities().text(plan.requirement_identity()),
            Some(requirement)
        );
        assert_eq!(plan.schema().identity_text(source_identity), requirement);
        assert_eq!(plan.schema(), &schema);
        assert!(
            SelectedProgramStorageEntryPlan::from_target_slot(
                slot,
                schema.clone(),
                "other requirement".into()
            )
            .is_err()
        );
        std::sync::Arc::make_mut(&mut schema.declaration)
            .methods
            .clear();
        assert!(
            SelectedProgramStorageEntryPlan::from_target_slot(slot, schema, requirement.into())
                .is_err()
        );
    }
}
