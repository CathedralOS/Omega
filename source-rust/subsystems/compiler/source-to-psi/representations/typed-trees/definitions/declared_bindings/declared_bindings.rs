/*
Declared binding queries read directly from eager `StateParameterTable`,
`StatementTable`, `MachineStateTable`, and `MachineDeclarationTable` indexes.
Neither query retains a second copy of types or any lazy cache. A name query
supplies metadata only; it authorizes no access or establishment.
*/

use crate::source_state::TypedTrees;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::signature::StateParameter;
use crate::source_state::spelled_declarations::roster_offset;
use crate::source_state::state::State;
use crate::source_state::statement::{StatementNode, TableLocalData};
use crate::source_state::types::TypeReferenceHandle;
use symbols::SymbolHandle;

const DIRECT_BINDING_ROWS: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq)]
enum BindingPosition {
    Parameter(u32),
    Local(u32),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BindingLookup {
    Unique(BindingPosition),
    Duplicate,
    Missing,
}

impl TypedTrees {
    /// The declared type of one plain name in this state. This infers nothing
    /// and supplies no authority when the expression or declaration is absent.
    pub fn declared_binding_type(
        &self,
        state: &State,
        name: ExpressionHandle,
    ) -> Option<TypeReferenceHandle> {
        if !self.expression_table.expression_is_valid(name) {
            return None;
        }
        let ExpressionNode::Name(path) = self.expression_table.expression(name) else {
            return None;
        };
        let symbol = path.resolved_symbol()?;
        if self
            .expression_table
            .checked_name_path_members(path.members)?
            .len()
            != 1
        {
            return None;
        }
        self.declared_binding_type_by_symbol(state, symbol)
    }

    /// The unique exact binder in this state's parameter and local rosters.
    pub fn declared_binding_type_by_symbol(
        &self,
        state: &State,
        symbol: SymbolHandle,
    ) -> Option<TypeReferenceHandle> {
        if !self.symbols.symbols().nodes().is_valid(symbol) {
            return None;
        }
        let parameters = self.tables.state_parameters.span(state.parameters)?;
        let statements = self
            .statement_table
            .checked_statements(state.statement_nodes)?;
        let position = match self.binding_lookup(state, parameters, statements, symbol) {
            BindingLookup::Unique(position) => position,
            BindingLookup::Duplicate => return None,
            BindingLookup::Missing => {
                // A block value's local is declared in the block's statements.
                // The state's own roster refuses a repeated binder, so the body
                // as a whole must also declare this one exactly once.
                let spans = self.body_statement_spans(state.statement_nodes);
                let mut locals = spans
                    .iter()
                    .skip(1)
                    .flat_map(|span| self.statement_table.statements(*span))
                    .filter_map(|statement| statement.as_local_data())
                    .filter(|local| local.symbol == symbol);
                let local = locals.next()?;
                if locals.next().is_some() {
                    return None;
                }
                return self
                    .type_reference_table
                    .contains_type_reference(local.type_reference)
                    .then_some(local.type_reference);
            }
        };
        let declared = match position {
            BindingPosition::Parameter(ordinal) => parameters.get(ordinal as usize)?.type_reference,
            BindingPosition::Local(ordinal) => {
                statements
                    .get(ordinal as usize)?
                    .as_local_data()?
                    .type_reference
            }
        };
        self.type_reference_table
            .contains_type_reference(declared)
            .then_some(declared)
    }

    pub fn state_local_declaration(
        &self,
        state: &State,
        symbol: SymbolHandle,
    ) -> Option<(usize, &TableLocalData)> {
        if !self.symbols.symbols().nodes().is_valid(symbol) {
            return None;
        }
        let parameters = self.tables.state_parameters.span(state.parameters)?;
        let statements = self
            .statement_table
            .checked_statements(state.statement_nodes)?;
        let BindingLookup::Unique(BindingPosition::Local(ordinal)) =
            self.binding_lookup(state, parameters, statements, symbol)
        else {
            return None;
        };
        let ordinal = ordinal as usize;
        Some((ordinal, statements.get(ordinal)?.as_local_data()?))
    }

    fn binding_lookup(
        &self,
        state: &State,
        parameters: arena::RootRows<'_, StateParameter>,
        statements: &[StatementNode],
        symbol: SymbolHandle,
    ) -> BindingLookup {
        // The measured tiny-body route costs less than hashing into the eager
        // symbol maps. Bound its inspected rows so growth cannot become quadratic.
        if parameters.len() + statements.len() <= DIRECT_BINDING_ROWS {
            let mut declarations = parameters
                .iter()
                .enumerate()
                .filter(|(_, parameter)| parameter.symbol == symbol)
                .map(|(position, _)| BindingPosition::Parameter(position as u32))
                .chain(
                    statements
                        .iter()
                        .enumerate()
                        .filter(|(_, statement)| {
                            statement
                                .as_local_data()
                                .is_some_and(|local| local.symbol == symbol)
                        })
                        .map(|(position, _)| BindingPosition::Local(position as u32)),
                );
            let Some(position) = declarations.next() else {
                return BindingLookup::Missing;
            };
            return if declarations.next().is_none() {
                BindingLookup::Unique(position)
            } else {
                BindingLookup::Duplicate
            };
        }
        let live_params = parameters.len() as u32;
        let live_statements = statements.len() as u32;
        let mut found: Option<BindingPosition> = None;
        if live_params > 0 {
            for &handle in self.tables.state_parameters.handles_for_symbol(symbol) {
                if let Some(offset) = roster_offset(state.parameters, live_params, handle) {
                    if found.is_some() {
                        return BindingLookup::Duplicate;
                    }
                    found = Some(BindingPosition::Parameter(offset));
                }
            }
        }
        if live_statements > 0 {
            for &handle in self.statement_table.local_handles_for_symbol(symbol) {
                if let Some(offset) = roster_offset(state.statement_nodes, live_statements, handle)
                {
                    if found.is_some() {
                        return BindingLookup::Duplicate;
                    }
                    found = Some(BindingPosition::Local(offset));
                }
            }
        }
        found.map_or(BindingLookup::Missing, BindingLookup::Unique)
    }

    fn state_bindings_well_formed(&self) -> bool {
        let Some(machines) = self.tables.machines.span(self.roots.machines) else {
            return false;
        };
        if self
            .tables
            .machines
            .all_state_spans_valid(&self.tables.machine_states)
            && self
                .tables
                .machine_states
                .all_parameter_spans_valid(&self.tables.state_parameters)
            && self
                .tables
                .machine_states
                .statements_envelope_prefix()
                .is_some_and(|(generation, max_end)| {
                    self.statement_table
                        .is_single_page_prefix_valid(generation, max_end)
                })
        {
            return true;
        }
        for machine in machines {
            let Some(states) = self.tables.machine_states.span(machine.states) else {
                return false;
            };
            for state in states {
                if self
                    .tables
                    .state_parameters
                    .span(state.parameters)
                    .is_none()
                    || self
                        .statement_table
                        .checked_statements(state.statement_nodes)
                        .is_none()
                {
                    return false;
                }
            }
        }
        true
    }

    pub fn local_data_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<(u32, u32, u32)> {
        let candidates = self.statement_table.local_handles_for_symbol(symbol);
        if candidates.is_empty() || !self.state_bindings_well_formed() {
            return Vec::new();
        }
        let machine_roster = self.roots.machines;
        let live_machines = self.tables.machines.span_or_empty(machine_roster).len() as u32;
        if live_machines == 0 {
            return Vec::new();
        }
        let mut positions = Vec::with_capacity(candidates.len());
        for &stmt_handle in candidates {
            if !self.statement_table.statement_is_valid(stmt_handle) {
                continue;
            }
            self.tables.machine_states.for_each_state_owning_statement(
                stmt_handle,
                |state_handle| {
                    let Some(state) = self.tables.machine_states.try_get(state_handle) else {
                        return;
                    };
                    let live_statements =
                        self.statement_table.statements(state.statement_nodes).len() as u32;
                    let Some(stmt_offset) =
                        roster_offset(state.statement_nodes, live_statements, stmt_handle)
                    else {
                        return;
                    };
                    for &machine_handle in self.tables.machines.machines_owning_state(state_handle)
                    {
                        let Some(machine_offset) =
                            roster_offset(machine_roster, live_machines, machine_handle)
                        else {
                            continue;
                        };
                        let machine = self.tables.machines.get(machine_handle);
                        let live_states = self
                            .tables
                            .machine_states
                            .span_or_empty(machine.states)
                            .len() as u32;
                        if let Some(state_offset) =
                            roster_offset(machine.states, live_states, state_handle)
                        {
                            positions.push((machine_offset, state_offset, stmt_offset));
                        }
                    }
                },
            );
        }
        if positions.len() > 1 {
            if !positions.is_sorted() {
                positions.sort_unstable();
            }
            positions.dedup();
        }
        positions
    }

    /// Root aliases and duplicate binders retain their multiplicity, even if
    /// they denote the same body span.
    pub fn unique_local_data_for_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&crate::source_state::statement::TableLocalData> {
        let candidates = self.statement_table.local_handles_for_symbol(symbol);
        if candidates.is_empty() || !self.state_bindings_well_formed() {
            return None;
        }
        let machine_roster = self.roots.machines;
        let live_machines = self.tables.machines.span_or_empty(machine_roster).len() as u32;
        if live_machines == 0 {
            return None;
        }
        let mut found: Option<(u32, u32, u32)> = None;
        let mut duplicate = false;
        for &stmt_handle in candidates {
            if duplicate {
                return None;
            }
            if !self.statement_table.statement_is_valid(stmt_handle) {
                continue;
            }
            self.tables.machine_states.for_each_state_owning_statement(
                stmt_handle,
                |state_handle| {
                    if duplicate {
                        return;
                    }
                    let Some(state) = self.tables.machine_states.try_get(state_handle) else {
                        return;
                    };
                    let live_statements =
                        self.statement_table.statements(state.statement_nodes).len() as u32;
                    let Some(stmt_offset) =
                        roster_offset(state.statement_nodes, live_statements, stmt_handle)
                    else {
                        return;
                    };
                    for &machine_handle in self.tables.machines.machines_owning_state(state_handle)
                    {
                        let Some(machine_offset) =
                            roster_offset(machine_roster, live_machines, machine_handle)
                        else {
                            continue;
                        };
                        let machine = self.tables.machines.get(machine_handle);
                        let live_states = self
                            .tables
                            .machine_states
                            .span_or_empty(machine.states)
                            .len() as u32;
                        if let Some(state_offset) =
                            roster_offset(machine.states, live_states, state_handle)
                        {
                            let position = (machine_offset, state_offset, stmt_offset);
                            match found {
                                None => found = Some(position),
                                Some(existing) if existing == position => {}
                                Some(_) => {
                                    duplicate = true;
                                    return;
                                }
                            }
                        }
                    }
                },
            );
        }
        if duplicate {
            return None;
        }
        let (machine, state, statement) = found?;
        let machine = self
            .tables
            .machines
            .span(self.roots.machines)?
            .get(machine as usize)?;
        let state = self
            .tables
            .machine_states
            .span(machine.states)?
            .get(state as usize)?;
        self.statement_table
            .checked_statements(state.statement_nodes)?
            .get(statement as usize)?
            .as_local_data()
    }

    /// Preserve the legacy first-match query without retaining another copy
    /// of declared types. Owner-aware typing above reads declaration coordinates.
    pub fn first_named_value_declared_type(
        &self,
        symbol: SymbolHandle,
        head_symbol: SymbolHandle,
    ) -> Option<TypeReferenceHandle> {
        if !symbol.is_valid() && !head_symbol.is_valid() {
            return None;
        }
        if symbol.is_valid()
            && let Some(constant) = self.const_declaration_by_symbol(symbol)
        {
            if constant.declared_type.is_valid() {
                return Some(constant.declared_type);
            }
            if let Ok(Some(bound)) = self.named_bound_callable_selection(symbol)
                && bound.type_reference.is_valid()
            {
                return Some(bound.type_reference);
            }
        }
        if symbol.is_valid()
            && symbol == head_symbol
            && let Some(&handle) = self
                .tables
                .state_parameters
                .handles_for_symbol(symbol)
                .first()
        {
            return Some(self.tables.state_parameters.get(handle).type_reference);
        }
        let matches = |binder| {
            (symbol.is_valid() && binder == symbol)
                || (head_symbol.is_valid() && binder == head_symbol)
        };
        for machine in self.tables.machines.span(self.roots.machines)? {
            for owned in self.tables.machine_owned_data.span(machine.owned_data)? {
                if matches(owned.symbol) {
                    return Some(owned.type_reference);
                }
            }
            for state in self.tables.machine_states.span(machine.states)? {
                for parameter in self.tables.state_parameters.span(state.parameters)? {
                    if matches(parameter.symbol) {
                        return Some(parameter.type_reference);
                    }
                }
                for local in self
                    .statement_table
                    .checked_statements(state.statement_nodes)?
                    .iter()
                    .filter_map(StatementNode::as_local_data)
                {
                    if matches(local.symbol) {
                        return Some(local.type_reference);
                    }
                }
            }
        }
        for proposition in self.tables.propositions.span(self.roots.propositions)? {
            for parameter in self.tables.state_parameters.span(proposition.parameters)? {
                if matches(parameter.symbol) {
                    return Some(parameter.type_reference);
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod tests;
