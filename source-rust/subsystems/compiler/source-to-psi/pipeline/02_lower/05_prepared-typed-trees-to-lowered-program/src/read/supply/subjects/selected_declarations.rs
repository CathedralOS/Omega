//! Demanded Build selection declarations and closed parameterized boundary
//! applications for `Program`.

use super::{Program, names_only};
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

impl Program<'_> {
    /// Roots every declaration named by Build selections (machines, data,
    /// boundaries, traits, and conformances), regardless of owning package.
    ///
    /// Native bindings claim both the named requirement and its boundary trait
    /// using the normal boundary reader so signatures and ceilings obey the
    /// same rules even when uncalled. Visibility was checked when the Build
    /// binding was approved. Unsupported selection kinds are refused; providers
    /// are checked through `supplied_slots`, not here.
    pub fn selected_declarations(
        &mut self,
        entry: MachineId,
        selected: &[SymbolHandle],
    ) -> Checked<()> {
        let typed = self.typed;
        for symbol in selected {
            if !self.is_demanded_toolchain_declaration(*symbol) {
                continue;
            }
            if let Some(owner) = typed
                .trait_definition_by_symbol(*symbol)
                .filter(|owner| owner.is_boundary)
            {
                self.claim_boundary_trait(entry, owner)?;
                continue;
            }
            if self.trait_declaration(entry, *symbol)?
                || self.conformance_declaration(entry, *symbol)?
            {
                self.admitted_declarations.include(*symbol);
                continue;
            }
            if self.select_native_provider(entry, *symbol)? {
                continue;
            }
            if typed.machine_by_symbol(*symbol).is_some() {
                let machine = self.subject_machine(*symbol)?;
                self.fixed_contracts
                    .push(crate::read::FixedContract::Interface(machine));
            } else if let Some(data) = self.data_declaration(*symbol) {
                let names_only = names_only(data);
                self.admitted_declarations.include(*symbol);
                if !names_only {
                    self.record(entry, *symbol)?;
                }
            } else if let Some((_, requirement)) = typed
                .trait_machine_signature(*symbol)
                .filter(|(owner, requirement)| owner.is_boundary && requirement.symbol == *symbol)
            {
                if requirement.type_parameters.is_empty() {
                    self.boundary_declaration(entry, *symbol)?;
                } else {
                    self.applied_boundaries(entry, *symbol)?;
                }
            } else if let Some(owner) = typed
                .trait_definition_by_symbol(*symbol)
                .filter(|owner| owner.is_boundary)
            {
                self.declared_service(entry, owner)?;
            } else if !symbol.is_valid() {
                return Err(crate::publication::identity(
                    entry,
                    "Build selection without a valid declaration symbol",
                ));
            } else {
                return Err(crate::reject(
                    entry,
                    self.declared_at(*symbol),
                    "Build selection that is not a machine, a data type or a boundary",
                ));
            }
        }
        Ok(())
    }

    /// Reads every closed stage-04 application of a parameterized boundary
    /// requirement (such as `utf8<const Units: u64, const Bytes: u64>`). If a
    /// library never closes any application itself, nothing is published here
    /// and each caller closes and reads its own application.
    fn applied_boundaries(&mut self, entry: MachineId, requirement: SymbolHandle) -> Checked<()> {
        let applications: Vec<SymbolHandle> = self
            .typed
            .closed_requirement_applications()
            .filter(|application| {
                application.template == requirement
                    && self.is_demanded_toolchain_declaration(application.signature.symbol)
            })
            .map(|application| application.signature.symbol)
            .collect();
        for application in applications {
            self.boundary_declaration(entry, application)?;
        }
        Ok(())
    }
}
