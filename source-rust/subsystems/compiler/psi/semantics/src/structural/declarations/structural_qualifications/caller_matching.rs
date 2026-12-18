// Parses canonical callable identities and matches access-policy caller routes against a module's
// checked machines and specializations.

use super::*;

/// Read caller descriptions through the canonical identity grammar. The
/// unversioned toolchain name is descriptive: its retained source bytes must
/// match the exact revision on the module's declaration before it can link.
pub(super) type CallerNominal = (OwnerForm, Option<[u8; 32]>, String);
#[derive(Default)]
pub(super) struct MachineCallerDescription {
    pub(super) depth: usize, // Current identity nesting depth; capped at 128 in `enter`.
    pub(super) remaining: usize, // Byte budget for copied identity fragments.
    pub(super) applications: usize, // Nesting depth inside static applications.
    pub(super) argument: u32, // Ordinal of the active top-level static argument.
    pub(super) root_names: Vec<Option<String>>, // Top-level names for slots 0..3 (machine, entry, signature).
    pub(super) static_arguments: Vec<String>,   // Static argument identities at ordinal >= 3.
    pub(super) machine: Vec<CallerNominal>, // Nominal owner(s) extracted for the machine declaration.
    pub(super) entry: Vec<CallerNominal>,   // Nominal owner(s) extracted for the entry declaration.
}
impl TypeIdentityPackageOwnerVisitor for MachineCallerDescription {
    fn enter(&mut self) -> Result<(), TypeIdentityVisitError> {
        if self.depth == 128 {
            return Err(TypeIdentityVisitError::ResourceLimitExceeded);
        }
        self.depth += 1;
        Ok(())
    }
    fn leave(&mut self) {
        self.depth -= 1;
    }
    fn reserve(&mut self, bytes: usize) -> Result<(), TypeIdentityVisitError> {
        self.remaining = self
            .remaining
            .checked_sub(bytes)
            .ok_or(TypeIdentityVisitError::ResourceLimitExceeded)?;
        Ok(())
    }
    fn package_owner(&mut self, _: [u8; 32]) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }
    fn embedded_name(&mut self, _: &str) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }
    fn descriptive_toolchain_owner(&mut self) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }
    fn nominal_declaration(
        &mut self,
        owner: OwnerForm,
        digest: Option<[u8; 32]>,
        path: &str,
    ) -> Result<(), TypeIdentityVisitError> {
        let rows = match (self.applications, self.argument) {
            (0, _) | (1, 0) => &mut self.machine,
            (1, 1) => &mut self.entry,
            _ => return Ok(()),
        };
        self.remaining = self
            .remaining
            .checked_sub(path.len())
            .ok_or(TypeIdentityVisitError::ResourceLimitExceeded)?;
        rows.push((owner, digest, path.to_owned()));
        Ok(())
    }
    fn enter_static_application(&mut self) -> Result<(), TypeIdentityVisitError> {
        self.applications += 1;
        Ok(())
    }
    fn leave_static_application(&mut self) {
        self.applications -= 1;
    }
    fn enter_static_argument(&mut self, ordinal: u32) -> Result<(), TypeIdentityVisitError> {
        if self.applications == 1 {
            self.argument = ordinal;
            self.root_names.push(None);
        }
        Ok(())
    }
    fn static_argument(
        &mut self,
        ordinal: u32,
        identity: &str,
    ) -> Result<(), TypeIdentityVisitError> {
        if self.applications == 1 && ordinal >= 3 {
            self.remaining = self
                .remaining
                .checked_sub(identity.len())
                .ok_or(TypeIdentityVisitError::ResourceLimitExceeded)?;
            self.static_arguments.push(identity.to_owned());
        }
        Ok(())
    }
    fn static_name(&mut self, name: &str) -> Result<(), TypeIdentityVisitError> {
        if self.applications == 1 && self.argument < 3 {
            let row = self
                .root_names
                .last_mut()
                .ok_or(TypeIdentityVisitError::MalformedIdentity)?;
            if row.is_some() {
                return Err(TypeIdentityVisitError::MalformedIdentity);
            }
            self.remaining = self
                .remaining
                .checked_sub(name.len())
                .ok_or(TypeIdentityVisitError::ResourceLimitExceeded)?;
            *row = Some(name.to_owned());
        }
        Ok(())
    }
}

fn caller_nominal_matches(
    actual: &CallerNominal,
    declared: &CallerNominal,
    revision_source: &[u8],
) -> bool {
    if actual.2 != declared.2 {
        return false;
    }
    match (actual.0, declared.0) {
        (OwnerForm::Package, OwnerForm::Package) => actual.1 == declared.1,
        (OwnerForm::ToolchainSource, OwnerForm::Toolchain) => {
            actual.1.is_some()
                && actual.1
                    == Some(source_provenance::toolchain_source_revision_digest(
                        revision_source,
                    ))
        }
        (OwnerForm::ToolchainSource, OwnerForm::ToolchainSource) => {
            actual.1.is_some()
                && actual.1 == declared.1
                && actual.1
                    == Some(source_provenance::toolchain_source_revision_digest(
                        revision_source,
                    ))
        }
        _ => false,
    }
}

pub(super) fn read_machine_caller_declaration(
    module: &TerminalModule,
    description: &schema_reflection::CallableDescription,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    callable: terminal_psi::TerminalIdentityIndex,
) -> Judged<MachineCallerDescription> {
    let error = |detail| StructuralQualificationError {
        violation: None,
        machine: None,
        detail,
    };
    let applied = std::str::from_utf8(&description.1[1])
        .map_err(|_| error("machine caller lost its applied identity"))?;
    let mut described = MachineCallerDescription {
        remaining: applied.len().saturating_mul(3),
        ..Default::default()
    };
    visit_static_argument_package_owners(applied, &mut described)
        .map_err(|_| error("machine caller has an invalid complete application description"))?;
    if described.root_names.len() < 3
        || described.root_names[..3].iter().any(Option::is_none)
        || described.machine.len() != 1
        || described.entry.len() != 1
    {
        return Err(error(
            "machine caller lost its original machine, entry or signature",
        ));
    }
    let exact = module
        .identities
        .text(declaration.identity())
        .ok_or_else(|| error("machine caller has no exact source declaration"))?;
    let mut retained = MachineCallerDescription {
        remaining: exact.len().saturating_mul(3),
        ..Default::default()
    };
    visit_type_identity_package_owners(exact, &mut retained)
        .map_err(|_| error("machine caller declaration has an invalid canonical identity"))?;
    let [actual] = retained.machine.as_slice() else {
        return Err(error(
            "machine caller declaration has no unique nominal owner",
        ));
    };
    let declared = &described.machine[0];
    if !caller_nominal_matches(actual, declared, &description.1[2]) {
        return Err(error(
            "machine caller describes another source declaration or revision",
        ));
    }
    // An applied caller additionally owes its checked static argument account
    // at the operation. The unspecialized identity already has no arguments
    // to hide, so its complete signature must match here too.
    if described.root_names.len() == 3
        && module.identities.text(callable) != described.root_names[2].as_deref()
    {
        return Err(error("machine caller route has another declared signature"));
    }
    Ok(described)
}

pub(super) fn machine_caller_application_matches(
    module: &TerminalModule,
    current: &TerminalMachine,
    description: &schema_reflection::CallableDescription,
    described: &MachineCallerDescription,
) -> Judged<bool> {
    let error = |detail| StructuralQualificationError {
        violation: None,
        machine: Some(current.id),
        detail,
    };
    let declaration = current
        .declaration
        .as_ref()
        .ok_or_else(|| error("current policy caller has no checked declaration"))?;
    let (entry, signature) = match &declaration.specialization {
        Some(application) => (&application.template_entry, application.template_callable),
        None => (&declaration.state, declaration.callable),
    };
    if described.root_names[2].as_deref() != module.identities.text(signature) {
        return Ok(false);
    }
    let text = module
        .identities
        .text(entry.identity())
        .ok_or_else(|| error("current caller has no exact original entry"))?;
    let mut expected = MachineCallerDescription {
        remaining: text.len().saturating_mul(3),
        ..Default::default()
    };
    visit_type_identity_package_owners(text, &mut expected)
        .map_err(|_| error("current caller's original entry has an invalid canonical identity"))?;
    let [entry] = expected.machine.as_slice() else {
        return Err(error("current caller has no unique original entry"));
    };
    let described_entry = &described.entry[0];
    if !caller_nominal_matches(entry, described_entry, &description.1[2]) {
        return Ok(false);
    }
    let arguments = &described.static_arguments;
    match &declaration.specialization {
        None => Ok(arguments.is_empty()),
        Some(specialization) => {
            let application = current
                .closed_reach_application
                .as_ref()
                .ok_or_else(|| error("current caller has no checked static argument account"))?;
            if specialization.capture.is_some() || application.capture.is_some() {
                return Err(error(
                    "current caller needs its complete checked capture argument account",
                ));
            }
            if specialization.commitment != application.specialization_commitment
                || specialization.template_semantic_declaration != application.template_identity
                || arguments.len() != application.telescope.len()
            {
                return Ok(false);
            }
            crate::calls::closed_reach::validate_machine_application_arguments(module, current)
                .map_err(error)?;
            for (argument, parameter) in arguments.iter().zip(&application.telescope) {
                match parameter {
                    terminal_psi::ClosedReachParameter::Type { argument: expected } => {
                        if argument != expected {
                            return Ok(false);
                        }
                    }
                    terminal_psi::ClosedReachParameter::Const { argument: expected } => {
                        if expected.index_identity().as_deref() != Some(argument.as_str()) {
                            return Ok(false);
                        }
                    }
                    terminal_psi::ClosedReachParameter::Machine(_)
                    | terminal_psi::ClosedReachParameter::Proposition { .. } => {
                        return Err(error(
                            "current caller needs its complete checked machine or proof argument account",
                        ));
                    }
                }
            }
            Ok(true)
        }
    }
}

/// Compare a description with this module's actual checked machine and its
/// complete entry/application. Matching a declaration supplies no invocation,
/// read, write or backing permission; those operation judgments remain separate.
pub fn caller_matches_machine(
    module: &TerminalModule,
    current: MachineId,
    caller: &(
        schema_reflection::CallableDescription,
        StructuralEstablishmentRoute,
    ),
) -> Judged<bool> {
    let current = module
        .machine(current)
        .ok_or(StructuralQualificationError {
            violation: None,
            machine: Some(current),
            detail: "policy caller is absent from the actual module",
        })?;
    let declaration = current
        .declaration
        .as_ref()
        .ok_or(StructuralQualificationError {
            violation: None,
            machine: Some(current.id),
            detail: "policy caller has no checked declaration",
        })?;
    let (description, route) = caller;
    let StructuralEstablishmentRoute::ExactMachine {
        declaration: owner,
        machine_identity,
    } = route
    else {
        return malformed(
            Some(current.id),
            "requirement caller needs its exact checked public application",
        );
    };
    if description.0 {
        return Ok(false);
    }
    let (expected_owner, semantic, callable, commitment) = match &declaration.specialization {
        Some(application) => (
            &application.template,
            application.template_semantic_declaration,
            application.template_callable,
            Some(&application.commitment),
        ),
        None => (
            &declaration.machine,
            declaration.semantic_declaration,
            declaration.callable,
            None,
        ),
    };
    let Some(signature) = module.identities.text(callable) else {
        return malformed(
            Some(current.id),
            "policy caller's checked signature is absent",
        );
    };
    if owner != expected_owner
        || module.identities.text(semantic).map(str::as_bytes) != Some(description.1[0].as_slice())
    {
        return Ok(false);
    }
    let expected =
        terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(signature, commitment);
    if module.identities.text(*machine_identity) != Some(expected.as_str()) {
        return Ok(false);
    }
    let described = read_machine_caller_declaration(module, description, owner, *machine_identity)?;
    machine_caller_application_matches(module, current, description, &described)
}
