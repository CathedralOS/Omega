//! Prepare the selected implementation of a generic boundary method for each
//! argument tuple used by that method's callers.

use super::application::specialize_application_with_mode;
use super::{GeneratedMachines, symbol_order};
use crate::source_state::TypedTrees;
use crate::source_state::trait_definition::AppliedTraitScope;
use diagnostics::{Diagnostic, PreparationRefusalKind};
use std::collections::HashSet;
use symbols::SymbolHandle;
use typed_trees::static_operand_binding::Stop;

pub(super) struct SelectedMethods {
    providers: Vec<(SymbolHandle, SymbolHandle, SymbolHandle)>,
    prepared: HashSet<(SymbolHandle, SymbolHandle)>,
    seen_conformances: usize,
}

impl SelectedMethods {
    pub(super) fn new(program: &TypedTrees, selections: &[crate::SelectedProvider]) -> Self {
        let mut selected = selections
            .iter()
            .map(|selection| program.implementation_value_head(selection.declaration))
            .collect::<Vec<_>>();
        selected.extend(Self::ordinary_conformances(program, 0));
        let mut methods = Self {
            providers: Vec::new(),
            prepared: HashSet::new(),
            seen_conformances: program.conformances().len(),
        };
        methods.add_providers(program, selected);
        methods
    }

    /// A call names an ordinary conformance itself, `Local::keep::<u8>(x)`
    /// or through a binder it was given. Its generic member is entered at
    /// the call's own closed application, as a selected provider's is. A
    /// generic implementation closed during specialization (`Second<Cell>`
    /// selected through `const Implementation: Choose<Cell>`) joins here.
    fn ordinary_conformances(program: &TypedTrees, from: usize) -> Vec<SymbolHandle> {
        program
            .conformances()
            .iter()
            .skip(from)
            .filter(|conformance| {
                conformance.type_parameters.is_empty()
                    && conformance.lifetime_parameters.is_empty()
                    && program
                        .trait_definition_by_symbol(conformance.trait_symbol)
                        .is_some_and(|declaration| !declaration.is_boundary)
            })
            .map(|conformance| program.implementation_value_head(conformance.symbol))
            .collect()
    }

    fn add_providers(&mut self, program: &TypedTrees, mut selected: Vec<SymbolHandle>) {
        selected.sort_unstable_by_key(|symbol| symbol_order(*symbol));
        selected.dedup();
        for symbol in selected {
            let Some(provider) = program.conformance_by_symbol(symbol) else {
                continue;
            };
            for row in &provider.rows {
                let entry = (row.requirement, symbol, row.realization_machine);
                if program
                    .machine_by_symbol(row.realization_machine)
                    .is_some_and(|machine| {
                        !machine.type_parameters.is_empty()
                            || !machine.conformance_bounds.is_empty()
                    })
                    && !self.providers.contains(&entry)
                {
                    self.providers.push(entry);
                }
            }
        }
        self.providers
            .sort_unstable_by_key(|&(requirement, _, _)| symbol_order(requirement));
    }

    pub(super) fn prepare_applications(
        &mut self,
        program: &mut TypedTrees,
        generated: &mut GeneratedMachines,
    ) -> Result<(), Vec<Diagnostic>> {
        let added = Self::ordinary_conformances(program, self.seen_conformances);
        self.seen_conformances = program.conformances().len();
        self.add_providers(program, added);
        if self.providers.is_empty() {
            return Ok(());
        }
        let mut pending = Vec::new();
        for closed in program.closed_requirement_applications() {
            let key = symbol_order(closed.template);
            let start = self
                .providers
                .partition_point(|&(requirement, _, _)| symbol_order(requirement) < key);
            for &(_, provider, member) in self.providers[start..]
                .iter()
                .take_while(|row| row.0 == closed.template)
            {
                let scope = program
                    .conformance_by_symbol(provider)
                    .and_then(|record| AppliedTraitScope::from_conformance(program, record))
                    .and_then(|scope| scope.declaring_scope(program, closed.declaring_trait));
                if scope.is_some_and(|scope| {
                    program.requirement_application_matches_contract_scope(
                        closed.signature.symbol,
                        &scope,
                    )
                }) && self.prepared.insert((member, closed.signature.symbol))
                {
                    pending.push((closed.signature.symbol, closed.application, member));
                }
            }
        }
        for (requirement, call, member) in pending {
            let declaration = program
                .machine_by_symbol(member)
                .expect("the selection retained its member");
            let parameters = program.machine_callable_parameters(declaration);
            let name = declaration.name.clone();
            let mut arguments = program
                .expression_table
                .static_machine_application_arguments(call)
                .to_vec();
            if arguments.len() != parameters.len() {
                return Err(vec![
                    Diagnostic::error(
                        "the selected method declares a different number of static parameters from its requirement",
                    )
                    .with_refusal_kind(PreparationRefusalKind::SelectedMethodParameterCountMismatch),
                ]);
            }
            let owner = program
                .expression_table
                .static_machine_application(call)
                .lexical_owner;
            let application = program.expression_table.retain_static_machine_application(
                requirement,
                name,
                &arguments,
            );
            program
                .expression_table
                .static_machine_application_mut(application)
                .lexical_owner = owner;
            specialize_application_with_mode(
                program,
                member,
                &parameters,
                application,
                &mut arguments,
                generated,
                true,
            )
            .map_err(|reason| {
                let detail = match reason {
                    Stop::Unserved(reason) => {
                        format!("cannot prepare the selected method: {reason}")
                    }
                    Stop::Rejected(reason) => reason,
                    Stop::Defect(reason) => reason.to_owned(),
                };
                vec![
                    Diagnostic::error(detail).with_refusal_kind(
                        PreparationRefusalKind::SelectedMethodSpecializationFailed,
                    ),
                ]
            })?
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "the selected method still has an open argument in a closed requirement",
                    )
                    .with_refusal_kind(PreparationRefusalKind::SelectedMethodOpenArgument),
                ]
            })?;
        }
        Ok(())
    }
}
