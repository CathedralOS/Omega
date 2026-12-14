use super::TraitDefinition;
use crate::source_state::{TypedTrees, signature::StateSignature};

impl TypedTrees {
    pub fn boundary_token_requirements(
        &self,
    ) -> impl Iterator<Item = (&TraitDefinition, &StateSignature)> {
        self.traits()
            .iter()
            .filter(|owner| owner.is_boundary)
            .flat_map(move |owner| {
                self.trait_machine_signatures(owner)
                    .iter()
                    .filter(|member| member.spelling.is_some())
                    .map(move |member| (owner, member))
            })
    }

    pub fn boundary_token_requirement(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<(&TraitDefinition, &StateSignature)> {
        self.trait_machine_signature(symbol)
            .filter(|(owner, member)| owner.is_boundary && member.spelling.is_some())
    }
}

/// An exact source requirement binding. Nomination supplies no proof or
/// execution authority; the compilation must judge the realization against
/// the original requirement before using it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Supply {
    pub slot: symbols::SymbolHandle,
    pub provider: symbols::SymbolHandle,
}

impl Supply {
    /// A supply names one requirement or every declared member of a trait.
    pub fn requirements<'trees>(
        &self,
        typed: &'trees TypedTrees,
    ) -> impl Iterator<Item = symbols::SymbolHandle> + 'trees {
        let (single, members) = match typed.trait_definition_by_symbol(self.slot) {
            Some(owner) => (None, typed.trait_machine_signatures(owner)),
            None => (Some(self.slot), arena::RootRows::default()),
        };
        single
            .into_iter()
            .chain(members.iter().map(|member| member.symbol))
    }

    /// Resolve only within the actual provider's nominal conformance rows.
    pub fn realization<'a>(
        &self,
        typed: &'a crate::source_state::TypedTrees,
        requirement: symbols::SymbolHandle,
    ) -> Result<&'a crate::source_state::machine::Machine, &'static str> {
        const NO_UNIQUE_REALIZATION: &str =
            "provider does not give the supplied requirement exactly one machine";
        // A record may name the requirement itself, or select an operation
        // that explicitly satisfies this member of a boundary token family.
        if let Some(record) = typed.conformance_by_symbol(self.provider) {
            let requirement_signature = typed.trait_machine_signature(requirement);
            let is_boundary_token = requirement_signature
                .is_some_and(|(owner, member)| owner.is_boundary && member.spelling.is_some());
            if requirement_signature.is_none()
                || (is_boundary_token
                    && !record.rows.iter().any(|row| row.requirement == requirement))
            {
                let mut selected: Option<&'a crate::source_state::machine::Machine> = None;
                for row in &record.rows {
                    let machine = typed
                        .machine_by_symbol(row.realization_machine)
                        .ok_or(NO_UNIQUE_REALIZATION)?;
                    let supplies = typed
                        .machine_trait_conformances(machine)
                        .iter()
                        .any(|edge| {
                            crate::source_state::machine::resolve_satisfied_declaration(
                                typed, machine, edge,
                            )
                            .is_some_and(|declaration| declaration.symbol() == requirement)
                        });
                    if !supplies {
                        continue;
                    }
                    let (_, member, _) = typed
                        .named_conformance_member(self.provider, row.requirement)
                        .map_err(|_| NO_UNIQUE_REALIZATION)?
                        .ok_or(NO_UNIQUE_REALIZATION)?;
                    if member.realization_machine != machine.symbol
                        || selected.is_some_and(|chosen| chosen.symbol != machine.symbol)
                    {
                        return Err(NO_UNIQUE_REALIZATION);
                    }
                    selected = Some(machine);
                }
                return selected.ok_or(NO_UNIQUE_REALIZATION);
            }
        }
        // A named implementation's row identifies the realization even
        // when it selects a machine declared outside the implementation.
        if let Some((_, row, _)) = typed
            .named_conformance_member(self.provider, requirement)
            .map_err(|_| NO_UNIQUE_REALIZATION)?
        {
            if row.requirement != requirement {
                return Err(NO_UNIQUE_REALIZATION);
            }
            return typed
                .machine_by_symbol(row.realization_machine)
                .ok_or(NO_UNIQUE_REALIZATION);
        }
        // Read retired data-owned sources far enough for the normal
        // declaration check to report the attachment violation.
        let mut realizing = typed.machines().iter().filter(|machine| {
            typed
                .machine_trait_conformances(machine)
                .iter()
                .any(|clause| clause.requirement_symbol == requirement)
                && crate::source_state::provider_declarations::satisfaction_provider_declaration(
                    typed, machine,
                ) == Some(self.provider)
        });
        match (realizing.next(), realizing.next()) {
            (Some(machine), None) => Ok(machine),
            _ => Err(NO_UNIQUE_REALIZATION),
        }
    }
}
