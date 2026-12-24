// Verifies that a Build entry machine's sole parameter is an executable mutable borrow of the toolchain `BuildPlan` type for the `build` module.

use semantic_vocabulary::MachineId;
use terminal_psi::{
    InvocationCodeScope, StructuralAccess, StructuralParameterDeclaration, TerminalModule,
};

/// Identifies the parameter the host may lend its Build to after source checking.
#[derive(Debug)]
pub struct CheckedBuildReceiver {
    invocation: InvocationCodeScope, // Must match the target module's invocation scope at lend time.
    machine: MachineId,              // Published entry machine holding the receiver parameter.
    receiver: StructuralParameterDeclaration,
    storage_identity: std::sync::Arc<str>, // Canonical storage identity of `BuildPlan` in this module.
    declaration_identity: std::sync::Arc<str>, // Canonical semantic declaration identity of the entry machine.
}

impl CheckedBuildReceiver {
    /// Check the actual invocation before the host lends its Build to this parameter.
    pub fn parameter_for<'module>(
        &self,
        module: &'module TerminalModule,
    ) -> Result<&'module StructuralParameterDeclaration, String> {
        if module.identities.invocation_scope() != Some(&self.invocation)
            || module.entry
                != Some(semantic_vocabulary::TargetMachineCallable::Machine(
                    self.machine,
                ))
        {
            return Err("Build receiver belongs to a different accepted invocation".into());
        }
        let entry = module
            .machine(self.machine)
            .ok_or("published Build entry is absent")?;
        let declaration = entry
            .declaration
            .as_ref()
            .ok_or("published Build entry lost its declaration")?;
        if module.identities.text(declaration.semantic_declaration)
            != Some(self.declaration_identity.as_ref())
        {
            return Err(
                "published Build entry differs from its admitted source declaration".into(),
            );
        }
        let [parameter] = entry.structural_parameters.as_slice() else {
            return Err("published Build entry lost its one receiver".into());
        };
        if !entry.parameters.is_empty()
            || entry.parameter_order != [terminal_psi::BoundaryParameterKind::Structural]
            || parameter.position != 0
            || parameter != &self.receiver
            || parameter.access != StructuralAccess::MutableBorrow
        {
            return Err("published Build entry differs from its admitted mutable receiver".into());
        }
        let storage = terminal_psi::find_structural_type(
            &module.types.structural_types,
            self.receiver.structural_type,
        )
        .ok_or("published Build receiver has no storage declaration")?;
        if module.identities.text(storage.identity) != Some(self.storage_identity.as_ref()) {
            return Err(
                "published Build receiver differs from its admitted storage identity".into(),
            );
        }
        Ok(parameter)
    }
}
