use crate::source_state::TypedTrees;

use crate::source_state::state::state_by_symbol;

use crate::source_state::{data, machine, signature, trait_definition};
use symbols::SymbolHandle;

impl TypedTrees {
    crate::source_state::typed_tree_table! {
        traits => traits(trait_definition::TraitDefinition) [push_trait_definition];
        conformances => conformances(trait_definition::Conformance) [push_conformance];
        machines => machines(machine::Machine) [push_machine], inline;
    }

    pub fn trait_definition_by_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&trait_definition::TraitDefinition> {
        self.with_call_target_index(|index| index.trait_by_symbol.get(&symbol).copied())
            .map(|position| self.traits().at(position as usize))
    }

    pub fn conformance_by_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&trait_definition::Conformance> {
        self.conformances()
            .iter()
            .find(|conformance| conformance.symbol == symbol)
    }

    /*
        The value identity of an implementation about to join the table.
        Only selection rows leave the constructor's binders out of the
        fields, so only then can a binder be unused or two names construct
        one value; every form this walk does not read counts as a use.
    */
    pub fn implementation_value_identity(
        &self,
        conformance: &trait_definition::Conformance,
    ) -> trait_definition::ImplementationValueIdentity {
        use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
        if conformance
            .rows
            .iter()
            .any(|row| row.source != trait_definition::ConformanceRowSource::Reference)
        {
            return Default::default();
        }
        /*
            One entry per node of the schema arguments in written order, so
            two argument lists are the same application exactly when their
            shapes are equal. A primitive has no declaration and is told
            apart by its name.
        */
        #[derive(PartialEq, Eq)]
        enum Shape {
            Declared(symbols::SymbolHandle),
            Primitive(String),
            Slice,
            Unit,
        }
        struct Uses<'program> {
            program: &'program TypedTrees,
            shape: Vec<Shape>,
            lifetimes: Vec<String>,
            closed: bool,
        }
        impl Uses<'_> {
            fn read(&mut self, reference: TypeReferenceHandle) {
                match self.program.type_reference_table.type_reference(reference) {
                    TypeReferenceNode::Named { symbol, name } => {
                        self.shape.push(if symbol.is_valid() {
                            Shape::Declared(*symbol)
                        } else {
                            Shape::Primitive(name.as_str().to_owned())
                        })
                    }
                    TypeReferenceNode::Slice { element_type } => {
                        self.shape.push(Shape::Slice);
                        self.read(*element_type);
                    }
                    TypeReferenceNode::Reference {
                        referee, lifetime, ..
                    } => {
                        self.lifetimes
                            .extend(lifetime.iter().map(|name| name.as_str().to_owned()));
                        self.closed &= lifetime.is_some();
                        self.read(*referee);
                    }
                    TypeReferenceNode::Generic {
                        base_symbol,
                        lifetime_arguments,
                        arguments,
                        ..
                    } => {
                        self.shape.push(Shape::Declared(*base_symbol));
                        self.lifetimes.extend(
                            lifetime_arguments
                                .iter()
                                .map(|name| name.as_str().to_owned()),
                        );
                        for argument in self.program.type_reference_handles(*arguments) {
                            self.read(*argument);
                        }
                    }
                    TypeReferenceNode::Unit => self.shape.push(Shape::Unit),
                    TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::Callable { .. } => self.closed = false,
                }
            }
        }
        let uses = |conformance: &trait_definition::Conformance| {
            let mut uses = Uses {
                program: self,
                shape: Vec::new(),
                lifetimes: Vec::new(),
                closed: true,
            };
            for argument in self.type_reference_handles(conformance.arguments) {
                uses.read(*argument);
            }
            uses
        };
        let own = uses(conformance);
        if !own.closed {
            return Default::default();
        }
        let unused_lifetimes = conformance
            .lifetime_parameters
            .iter()
            .enumerate()
            .map(|(ordinal, lifetime)| {
                !conformance
                    .trait_lifetime_arguments
                    .iter()
                    .any(|argument| *argument as usize == ordinal)
                    && !own.lifetimes.iter().any(|name| name == lifetime.as_str())
            })
            .collect::<Vec<_>>();
        let unused_parameters = self
            .data_type_parameters
            .span_or_empty(conformance.type_parameters)
            .iter()
            .map(|parameter| !own.shape.contains(&Shape::Declared(parameter.symbol)))
            .collect::<Vec<_>>();
        let all_unused = |identity: &trait_definition::ImplementationValueIdentity| {
            identity
                .unused_lifetimes
                .iter()
                .chain(&identity.unused_parameters)
                .all(|unused| *unused)
        };
        let mut identity = trait_definition::ImplementationValueIdentity {
            representative: symbols::SymbolHandle::invalid(),
            unused_lifetimes,
            unused_parameters,
        };
        if all_unused(&identity) && own.lifetimes.is_empty() {
            identity.representative = self
                .conformances()
                .iter()
                .find(|earlier| {
                    let known = &earlier.value_identity;
                    !known.representative.is_valid()
                        && known.unused_parameters.len()
                            == self.conformance_type_parameters(earlier).len()
                        && known.unused_lifetimes.len() == earlier.lifetime_parameters.len()
                        && all_unused(known)
                        && earlier.trait_symbol == conformance.trait_symbol
                        && earlier.rows.len() == conformance.rows.len()
                        && earlier
                            .rows
                            .iter()
                            .zip(&conformance.rows)
                            .all(|(left, right)| {
                                left.source == trait_definition::ConformanceRowSource::Reference
                                    && left.declaring_trait == right.declaring_trait
                                    && left.requirement == right.requirement
                                    && left.realization_machine == right.realization_machine
                                    && left.realization_state == right.realization_state
                            })
                        && {
                            let earlier = uses(earlier);
                            earlier.closed
                                && earlier.lifetimes.is_empty()
                                && earlier.shape == own.shape
                        }
                })
                .map_or_else(symbols::SymbolHandle::invalid, |earlier| earlier.symbol);
        }
        identity
    }

    /* The declaration whose name stands for the value `symbol` constructs. */
    pub fn implementation_value_head(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> symbols::SymbolHandle {
        self.implementation_value_identity_of(symbol)
            .map(|identity| identity.representative)
            .filter(|representative| representative.is_valid())
            .unwrap_or(symbol)
    }

    /* Whether the argument at a binder position is part of the constructed value. */
    pub fn application_lifetime_is_relevant(
        &self,
        symbol: symbols::SymbolHandle,
        ordinal: usize,
    ) -> bool {
        !self
            .implementation_value_identity_of(symbol)
            .and_then(|identity| identity.unused_lifetimes.get(ordinal))
            .is_some_and(|unused| *unused)
    }

    pub fn application_argument_is_relevant(
        &self,
        symbol: symbols::SymbolHandle,
        ordinal: usize,
    ) -> bool {
        !self
            .implementation_value_identity_of(symbol)
            .and_then(|identity| identity.unused_parameters.get(ordinal))
            .is_some_and(|unused| *unused)
    }

    fn implementation_value_identity_of(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&trait_definition::ImplementationValueIdentity> {
        (symbol.is_valid() && self.symbols.get(symbol).kind == symbols::SymbolKind::Conformance)
            .then(|| self.conformance_by_symbol(symbol))
            .flatten()
            .map(|conformance| &conformance.value_identity)
    }

    crate::source_state::declaration_columns! {
        conformance_type_parameters(conformance: trait_definition::Conformance)
            -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
        trait_type_parameters(trait_definition: trait_definition::TraitDefinition)
            -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
        trait_requirements(trait_definition: trait_definition::TraitDefinition)
            -> rows[trait_definition::TraitRequirement] = trait_requirements.requires
            [push_trait_requirement];
        trait_machine_signatures(trait_definition: trait_definition::TraitDefinition)
            -> rows[signature::StateSignature] = trait_machine_signatures.machines
            [push_trait_machine_signature];
        #[inline]
        machine_type_parameters(machine: machine::Machine)
            -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
        machine_owned_data(machine: machine::Machine)
            -> rows[machine::OwnedData] = machine_owned_data.owned_data
            [push_machine_owned_data];
        machine_trait_conformances(machine: machine::Machine)
            -> rows[machine::TraitConformance] = machine_trait_conformances.satisfies
            [push_machine_trait_conformance];
        machine_invokes(machine: machine::Machine)
            -> rows[signature::AuthoredInvocation] = signature_invokes.invokes
            [push_machine_invoke];
        machine_contracts(machine: machine::Machine)
            -> rows[signature::SignatureContract] = signature_contracts.contracts
            [push_machine_contract];
        #[inline]
        machine_states(machine: machine::Machine)
            -> rows[crate::source_state::state::State] = machine_states.states
            [push_machine_state];
        #[inline]
        state_parameters(state: crate::source_state::state::State)
            -> rows[signature::StateParameter] = state_parameters.parameters
            [push_state_parameter];
        #[inline]
        state_contracts(state: crate::source_state::state::State)
            -> rows[signature::SignatureContract] = signature_contracts.contracts
            [push_state_contract];
        state_signature_parameters(signature: signature::StateSignature)
            -> rows[signature::StateParameter] = state_parameters.parameters
            [push_state_signature_parameter];
        state_signature_type_parameters(signature: signature::StateSignature)
            -> rows[data::TypeParameter] = data_type_parameters.type_parameters;
        state_signature_invokes(signature: signature::StateSignature)
            -> rows[signature::AuthoredInvocation] = signature_invokes.invokes
            [push_state_signature_invoke];
        state_signature_contracts(signature: signature::StateSignature)
            -> rows[signature::SignatureContract] = signature_contracts.contracts
            [push_state_signature_contract];
    }

    pub fn trait_machine_signature_by_symbol(
        &self,
        trait_definition: &trait_definition::TraitDefinition,
        symbol: symbols::SymbolHandle,
    ) -> Option<&signature::StateSignature> {
        self.trait_machine_signatures(trait_definition)
            .iter()
            .find(|candidate| candidate.symbol == symbol)
            .or_else(|| {
                self.trait_definition_by_symbol(trait_definition.symbol)?
                    .refinement_clauses
                    .iter()
                    .map(|clause| &clause.signature)
                    .find(|signature| signature.symbol == symbol)
            })
            .or_else(|| {
                self.closed_requirement_application(symbol)
                    .filter(|application| application.declaring_trait == trait_definition.symbol)
                    .map(|application| application.signature)
            })
    }

    pub fn machine_parameter_contract_view<'program>(
        &'program self,
        contract: &'program data::MachineParameterContract,
    ) -> Option<data::MachineParameterContractView<'program>> {
        match contract {
            data::MachineParameterContract::RequirementIdentity => None,
            data::MachineParameterContract::Structural(signature) => {
                Some(data::MachineParameterContractView::Structural(signature))
            }
            data::MachineParameterContract::Nominal {
                trait_definition,
                requirement,
                instantiated,
                ..
            } => {
                let trait_definition = self.trait_definition_by_symbol(*trait_definition)?;
                let declared =
                    self.trait_machine_signature_by_symbol(trait_definition, *requirement)?;
                Some(data::MachineParameterContractView::Nominal {
                    trait_definition,
                    requirement: instantiated.as_deref().unwrap_or(declared),
                })
            }
        }
    }

    pub fn realized_machine_named(&self, name: &str) -> Option<&machine::Machine> {
        self.machines()
            .iter()
            .find(|machine| machine.target.is_none() && machine.name.as_str() == name)
    }

    pub fn machine_states_named(
        &self,
        symbol: SymbolHandle,
    ) -> impl Iterator<Item = (&machine::Machine, &crate::source_state::state::State)> + '_ {
        self.state_positions_for_symbol(symbol).into_iter().map(
            |(machine_position, state_position)| {
                let machine = self.machines().at(machine_position as usize);
                (
                    machine,
                    self.machine_states(machine).at(state_position as usize),
                )
            },
        )
    }

    pub fn machine_or_state_symbol(
        &self,
        machine: &machine::Machine,
        symbol: SymbolHandle,
    ) -> bool {
        machine.symbol == symbol
            || self
                .machine_states(machine)
                .iter()
                .any(|state| state.symbol == symbol)
    }

    pub fn trait_machine_signature(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(
        &trait_definition::TraitDefinition,
        &signature::StateSignature,
    )> {
        if let Some((trait_index, signature_index)) =
            self.with_call_target_index(|index| index.trait_signature.get(&symbol).copied())
        {
            let trait_definition = self.traits().at(trait_index as usize);
            let signature = self
                .trait_machine_signatures(trait_definition)
                .at(signature_index as usize);
            return Some((trait_definition, signature));
        }
        if symbol.is_valid()
            && let Some(owner) = self.trait_definition_by_symbol(self.symbols.get(symbol).parent)
            && let Some(clause) = owner
                .refinement_clauses
                .iter()
                .find(|clause| clause.signature.symbol == symbol)
        {
            return Some((owner, &clause.signature));
        }
        let application = self.closed_requirement_application(symbol)?;
        let trait_definition = self.trait_definition_by_symbol(application.declaring_trait)?;
        Some((trait_definition, application.signature))
    }

    pub fn machine(&self, symbol: symbols::SymbolHandle) -> Option<&machine::Machine> {
        self.machine_by_symbol(symbol)
    }

    pub fn machine_state(
        &self,
        machine_symbol: SymbolHandle,
        state_symbol: SymbolHandle,
    ) -> Option<(&machine::Machine, &crate::source_state::state::State)> {
        let machine = self.machine(machine_symbol)?;
        let state = state_by_symbol(self.machine_states(machine), state_symbol)?;
        Some((machine, state))
    }

    #[inline]
    pub fn machine_mut(&mut self, position: usize) -> &mut machine::Machine {
        assert!(
            position < self.roots.machines.len(),
            "machine position out of bounds"
        );
        self.tables
            .machines
            .get_mut(self.roots.machines.handle_at(position as u32))
    }

    pub fn set_machine(&mut self, position: usize, machine: machine::Machine) {
        assert!(
            position < self.roots.machines.len(),
            "machine position out of bounds"
        );
        self.tables
            .machines
            .set(self.roots.machines.handle_at(position as u32), machine);
    }

    pub fn declaration_type_parameters(
        &self,
        symbol: SymbolHandle,
    ) -> arena::RootRows<'_, data::TypeParameter> {
        use symbols::SymbolKind;
        match self.symbols.get(symbol).kind {
            SymbolKind::Data => self
                .data_definition_by_symbol(symbol)
                .map(|declaration| self.data_type_parameters(declaration)),
            SymbolKind::TypeAlias => self
                .type_aliases()
                .iter()
                .find(|alias| alias.symbol == symbol)
                .map(|alias| {
                    self.data_type_parameters
                        .span_or_empty(alias.type_parameters)
                }),
            SymbolKind::Domain => crate::source_state::domain::domain_by_symbol(self, symbol)
                .map(|declaration| self.domain_type_parameters(declaration)),
            SymbolKind::Trait => self
                .trait_definition_by_symbol(symbol)
                .map(|declaration| self.trait_type_parameters(declaration)),
            SymbolKind::Conformance => self
                .conformance_by_symbol(symbol)
                .map(|declaration| self.conformance_type_parameters(declaration)),
            SymbolKind::MachineParameter => self
                .retained_static_machine_contract(symbol)
                .map(|contract| self.state_signature_type_parameters(contract.signature())),
            SymbolKind::Machine | SymbolKind::State => self
                .machine_by_own_or_state_symbol(symbol)
                .map(|declaration| self.machine_type_parameters(declaration))
                .or_else(|| {
                    self.trait_machine_signature(symbol)
                        .map(|(_, signature)| self.state_signature_type_parameters(signature))
                })
                .or_else(|| {
                    self.retained_static_machine_contract(symbol)
                        .map(|contract| self.state_signature_type_parameters(contract.signature()))
                })
                .or_else(|| {
                    self.prepared_callable_signatures()
                        .find(|signature| signature.symbol == symbol)
                        .map(|signature| self.state_signature_type_parameters(signature))
                })
                .or_else(|| {
                    self.runtime_callable_contracts
                        .iter()
                        .find(|(_, contract)| contract.signature.symbol == symbol)
                        .map(|(_, contract)| {
                            self.state_signature_type_parameters(&contract.signature)
                        })
                }),
            SymbolKind::Operator => self
                .operator_definition_by_symbol(symbol)
                .map(|declaration| {
                    self.data_type_parameters
                        .span_or_empty(declaration.type_parameters)
                }),
            _ => None,
        }
        .unwrap_or_default()
    }

    pub fn machine_parameter_signature_in(
        &self,
        machine: &machine::Machine,
        symbol: SymbolHandle,
    ) -> Option<&signature::StateSignature> {
        self.machine_parameter_contract_in(machine, symbol)
            .map(data::MachineParameterContractView::signature)
    }

    pub fn machine_parameter_contract_in(
        &self,
        machine: &machine::Machine,
        symbol: SymbolHandle,
    ) -> Option<data::MachineParameterContractView<'_>> {
        self.machine_parameter_contract_in_with_scope_parents(machine, symbol, |owner| {
            self.declaration_scope_parent(owner)
        })
    }

    pub(crate) fn machine_parameter_contract_in_with_scope_parents<'program>(
        &'program self,
        machine: &machine::Machine,
        symbol: SymbolHandle,
        mut scope_parent: impl FnMut(SymbolHandle) -> SymbolHandle,
    ) -> Option<data::MachineParameterContractView<'program>> {
        let mut parameters = self.machine_type_parameters(machine);
        let mut nearer_names = std::collections::BTreeSet::new();
        let mut enclosing = machine.symbol;
        let mut visited = Vec::new();
        loop {
            if let Some(parameter) = parameters
                .iter()
                .find(|parameter| parameter.symbol == symbol)
            {
                if nearer_names.contains(parameter.name.as_str()) {
                    return None;
                }
                return match &parameter.kind {
                    data::TypeParameterKind::Machine { contract } => {
                        self.machine_parameter_contract_view(contract)
                    }
                    _ => None,
                };
            }
            nearer_names.extend(parameters.iter().map(|parameter| parameter.name.as_str()));
            enclosing = scope_parent(enclosing);
            if !enclosing.is_valid() || visited.contains(&enclosing) {
                return None;
            }
            visited.push(enclosing);
            parameters = if let Some(parent) = self.machine_declaration_for_lexical_scope(enclosing)
            {
                self.machine_type_parameters(parent)
            } else if let Some(map) = self.conformance_by_symbol(enclosing) {
                self.conformance_type_parameters(map)
            } else {
                Default::default()
            };
        }
    }

    pub fn retained_static_machine_contract(
        &self,
        symbol: SymbolHandle,
    ) -> Option<data::MachineParameterContractView<'_>> {
        if !symbol.is_valid() {
            return None;
        }
        self.with_type_parameter_declarations(symbol, |rows| {
            rows.iter().find_map(|handle| {
                let parameter = self.data_type_parameters.get(*handle);
                let data::TypeParameterKind::Machine { contract } = &parameter.kind else {
                    return None;
                };
                self.machine_parameter_contract_view(contract)
            })
        })
    }

    pub fn machine_parameter_signature(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(&machine::Machine, &signature::StateSignature)> {
        self.retained_static_machine_contract(symbol)?;
        self.machines().iter().find_map(|machine| {
            self.machine_parameter_signature_in(machine, symbol)
                .map(|signature| (machine, signature))
        })
    }

    /// A proof's declared contract does not select executable code. Keep
    /// this lookup separate from `retained_static_machine_contract` so a
    /// logical argument cannot satisfy a callback request.
    pub fn proof_parameter_contract(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&signature::StateSignature> {
        if !symbol.is_valid() || !self.symbols.symbols().nodes().is_valid(symbol) {
            return None;
        }
        self.with_type_parameter_declarations(symbol, |rows| {
            let mut found = None;
            for handle in rows {
                if !self.data_type_parameters.is_valid(*handle) {
                    return None;
                }
                let parameter = self.data_type_parameters.get(*handle);
                let data::TypeParameterKind::Proof { contract } = &parameter.kind else {
                    return None;
                };
                if found.is_some_and(|previous| previous != contract) {
                    return None;
                }
                found = Some(contract);
            }
            found
        })
    }

    /*
        A machine's `crashes` clause is a ceiling its body and calls are
        checked against, instead of a request to infer the routes, when
        anything fixes that ceiling: a public or bodyless declaration, an
        authored route, or `crashes none`. The last leaves no contract row
        to find, so a private body that wrote it is told from one that
        omitted the clause by `declares_no_crash_route` alone. A member
        that realizes a trait requirement which wrote `crashes none` is
        held to that empty ceiling too: generics.md, "`crashes none`
        admitting only crash-free members".
    */
    pub fn state_in_machine(
        &self,
        machine: &machine::Machine,
        symbol: SymbolHandle,
    ) -> Option<&crate::source_state::state::State> {
        state_by_symbol(self.machine_states(machine), symbol)
    }

    pub fn machine_holding_state(&self, state_symbol: SymbolHandle) -> Option<&machine::Machine> {
        if !state_symbol.is_valid() {
            return None;
        }
        let symbol = self.symbols.get(state_symbol);
        let parent = symbol.parent;
        let parent_machine_position = self.machine_position_by_symbol(parent);
        self.with_state_positions_for_symbol(state_symbol, |positions| {
            let mut other = None;
            for (machine_position, _) in positions {
                let machine = self.machines().at(*machine_position as usize);
                if parent_machine_position == Some(*machine_position as usize) {
                    return Some(machine);
                }
                if other.is_none() && machine.symbol != parent {
                    other = Some(machine);
                }
            }
            if !self.may_name_stored_state(symbol) {
                return None;
            }
            other
        })
    }

    pub fn may_name_stored_state(&self, symbol: &symbols::Symbol) -> bool {
        matches!(
            symbol.kind,
            symbols::SymbolKind::State | symbols::SymbolKind::Unknown
        ) && self.symbols.get(symbol.parent).kind != symbols::SymbolKind::Trait
    }

    pub fn state_by_symbol(
        &self,
        state_symbol: SymbolHandle,
    ) -> Option<&crate::source_state::state::State> {
        self.machine_holding_state(state_symbol)
            .and_then(|machine| state_by_symbol(self.machine_states(machine), state_symbol))
    }

    pub fn state_parameter_by_symbol(
        &self,
        state: &crate::source_state::state::State,
        symbol: SymbolHandle,
    ) -> Option<&signature::StateParameter> {
        self.state_parameters(state)
            .iter()
            .find(|parameter| parameter.symbol == symbol)
    }

    pub fn immutable_local_initializer(
        &self,
        symbol: SymbolHandle,
    ) -> Option<crate::source_state::expression::ExpressionHandle> {
        if !self.symbols.symbols().nodes().is_valid(symbol) {
            return None;
        }
        let binding = self.symbols.get(symbol);
        if binding.kind != symbols::SymbolKind::Local {
            return None;
        }
        let state = binding.parent;
        if !self.symbols.symbols().nodes().is_valid(state) {
            return None;
        }
        let owner = self.symbols.get(state).parent;
        let machine = self.machine_by_symbol(owner)?;
        let state = self.state_in_machine(machine, state)?;
        let (_, local) = self.state_local_declaration(state, symbol)?;
        if local.is_mutable {
            return None;
        }
        local.ordinary_value_initializer()
    }
}

#[cfg(test)]
mod tests {
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{MachineParameterContract, TypeParameter, TypeParameterKind};
    use crate::source_state::machine::Machine;
    use crate::source_state::signature::StateSignature;
    use crate::source_state::state::State;
    use arena::HandleSpan;
    use symbols::SymbolHandle;

    fn assert_state_lookups_match_roster(program: &TypedTrees, symbols: &[SymbolHandle]) {
        for &symbol in symbols {
            let expected: Vec<_> = program
                .machines()
                .iter()
                .flat_map(|machine| {
                    program
                        .machine_states(machine)
                        .iter()
                        .filter(move |state| state.symbol == symbol)
                        .map(move |state| (machine, state))
                })
                .collect();
            let actual: Vec<_> = program.machine_states_named(symbol).collect();
            assert_eq!(actual.len(), expected.len());
            for ((actual_machine, actual_state), (expected_machine, expected_state)) in
                actual.iter().zip(&expected)
            {
                assert!(std::ptr::eq(*actual_machine, *expected_machine));
                assert!(std::ptr::eq(*actual_state, *expected_state));
            }
            let expected_owner = program
                .machines()
                .iter()
                .find(|machine| program.machine_or_state_symbol(machine, symbol));
            assert_eq!(
                program
                    .machine_by_own_or_state_symbol(symbol)
                    .map(std::ptr::from_ref),
                expected_owner.map(std::ptr::from_ref)
            );
            let expected_entry = program.machines().iter().find_map(|machine| {
                program
                    .machine_states(machine)
                    .first()
                    .filter(|entry| entry.symbol == symbol)
                    .map(|entry| (machine, entry))
            });
            assert_eq!(
                program
                    .machine_by_entry_state_symbol(symbol)
                    .map(|(machine, state)| (
                        std::ptr::from_ref(machine),
                        std::ptr::from_ref(state)
                    )),
                expected_entry.map(|(machine, state)| (
                    std::ptr::from_ref(machine),
                    std::ptr::from_ref(state)
                ))
            );
            for &machine_symbol in symbols {
                let expected_position = (machine_symbol.is_valid() && symbol.is_valid())
                    .then(|| {
                        program
                            .machines()
                            .iter()
                            .filter(|machine| machine.symbol == machine_symbol)
                            .find_map(|machine| {
                                program
                                    .machine_states(machine)
                                    .iter()
                                    .position(|state| state.symbol == symbol)
                            })
                    })
                    .flatten();
                assert_eq!(
                    program.state_position_by_symbol(machine_symbol, symbol),
                    expected_position
                );
            }
        }
    }

    #[test]
    fn projected_state_owner_prefers_the_first_logical_parent() {
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let parent = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("parent"));
        let other = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("other"));
        let entry = symbols
            .insert_children(
                parent,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .start();
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..TypedTrees::default()
        };
        let mut machine = Machine {
            symbol: other,
            ..Machine::default()
        };
        program.push_machine_state(
            &mut machine,
            State {
                symbol: entry,
                ..State::default()
            },
        );
        program.push_machine(machine.clone());
        machine.symbol = parent;
        program.push_machine(machine);
        let original = program.roots.machines;
        let projected = program.tables.machines.project(original, |_| true);
        program.roots.machines = projected;
        assert!(std::ptr::eq(
            program.tables.machines.get(original.handle_at(1)),
            program.tables.machines.get(projected.handle_at(1)),
        ));
        assert_eq!(program.machine_holding_state(entry).unwrap().symbol, parent);

        // Both versions have the same symbol; root order, not the shared
        // record address, chooses which logical parent the reader returns.
        program.roots.machines = HandleSpan::from_parts(original.start(), 4);
        program.machine_mut(1).is_public = true;
        assert!(program.machine_holding_state(entry).unwrap().is_public);
        program.roots.machines = projected;
        assert!(!program.machine_holding_state(entry).unwrap().is_public);
    }

    #[test]
    fn state_lookup_preserves_roster_order_duplicates_and_mutation() {
        let first = SymbolHandle::from_parts(1, 1);
        let second = SymbolHandle::from_parts(2, 1);
        let shared = SymbolHandle::from_parts(3, 1);
        let replaced = SymbolHandle::from_parts(3, 2);
        let symbols = [first, second, shared, replaced, SymbolHandle::invalid()];
        let mut program = TypedTrees::default();
        assert_state_lookups_match_roster(&program, &symbols);
        for (machine_symbol, states) in [
            (first, vec![first, shared, second]),
            (second, vec![shared, shared]),
            (first, vec![replaced]),
            (SymbolHandle::invalid(), vec![SymbolHandle::invalid()]),
        ] {
            let mut machine = Machine {
                symbol: machine_symbol,
                ..Machine::default()
            };
            for symbol in states {
                program.push_machine_state(
                    &mut machine,
                    State {
                        symbol,
                        ..State::default()
                    },
                );
            }
            program.push_machine(machine);
            assert_state_lookups_match_roster(&program, &symbols);
        }
        let snapshot = program.clone();
        let machine = program.machines()[0].clone();
        program
            .machine_states
            .get_mut(machine.states.handle_at(1))
            .symbol = replaced;
        assert_state_lookups_match_roster(&program, &symbols);
        assert_state_lookups_match_roster(&snapshot, &symbols);

        let original = program.roots.machines;
        program.machine_mut(0).symbol = replaced;
        program.roots.machines = HandleSpan::from_parts(original.start(), original.count() - 1);
        assert_state_lookups_match_roster(&program, &symbols);
        program.roots.machines = HandleSpan::from_parts(original.start(), 2);
        assert_state_lookups_match_roster(&program, &symbols);
        program.roots.machines = HandleSpan::from_parts(original.handle_at(1), 2);
        assert_state_lookups_match_roster(&program, &symbols);
        program.roots.machines = original;
        program.machine_mut(0).symbol = replaced;
        assert_state_lookups_match_roster(&program, &symbols);
    }

    #[test]
    fn machine_parameter_lookup_refreshes_misses_without_selecting_index_duplicates() {
        let original = SymbolHandle::from_parts(1, 1);
        let replacement = SymbolHandle::from_parts(1, 2);
        let contract_symbol = SymbolHandle::from_parts(2, 1);
        let mut program = TypedTrees::default();
        assert!(program.machine_parameter_signature(original).is_none());
        let mut machine = Machine::default();
        let parameter = program.data_type_parameters.append_to_span(
            &mut machine.type_parameters,
            TypeParameter {
                symbol: original,
                kind: TypeParameterKind::Machine {
                    contract: MachineParameterContract::Structural(StateSignature {
                        symbol: contract_symbol,
                        ..StateSignature::default()
                    }),
                },
                ..TypeParameter::default()
            },
        );
        program.push_machine(machine);
        assert_eq!(
            program
                .machine_parameter_signature(original)
                .map(|(_, signature)| signature.symbol),
            Some(contract_symbol)
        );
        assert!(program.machine_parameter_signature(replacement).is_none());
        program.data_type_parameters.get_mut(parameter).symbol = replacement;
        assert!(program.machine_parameter_signature(original).is_none());
        assert_eq!(
            program
                .machine_parameter_signature(replacement)
                .map(|(_, signature)| signature.symbol),
            Some(contract_symbol)
        );

        program.data_type_parameters.insert(TypeParameter {
            symbol: replacement,
            ..TypeParameter::default()
        });
        assert_eq!(
            program
                .machine_parameter_signature(replacement)
                .map(|(_, signature)| signature.symbol),
            Some(contract_symbol)
        );
        assert!(
            program
                .machine_parameter_signature(SymbolHandle::invalid())
                .is_none()
        );
    }

    #[test]
    fn machine_lookup_retains_first_match_and_refreshes_after_mutation() {
        let original = SymbolHandle::from_parts(1, 1);
        let replacement = SymbolHandle::from_parts(1, 2);
        let mut program = TypedTrees::default();
        program.push_machine(Machine {
            symbol: original,
            ..Machine::default()
        });
        assert_eq!(
            program.machine(original).map(|machine| machine.is_public),
            Some(false)
        );
        assert!(program.machine(replacement).is_none());
        assert!(program.machine(SymbolHandle::invalid()).is_none());

        program.push_machine(Machine {
            symbol: original,
            is_public: true,
            ..Machine::default()
        });
        assert_eq!(
            program.machine(original).map(|machine| machine.is_public),
            Some(false)
        );

        let snapshot = program.clone();
        program.machine_mut(0).symbol = replacement;
        assert_eq!(
            program.machine(original).map(|machine| machine.is_public),
            Some(true)
        );
        assert_eq!(
            program
                .machine(replacement)
                .map(|machine| machine.is_public),
            Some(false)
        );
        assert_eq!(
            snapshot.machine(original).map(|machine| machine.is_public),
            Some(false)
        );
        assert!(snapshot.machine(replacement).is_none());
    }
}
