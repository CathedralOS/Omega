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
        self.trait_position_by_symbol(symbol)
            .map(|position| self.traits().at(position))
    }

    pub fn conformance_by_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&trait_definition::Conformance> {
        self.conformance_position_by_symbol(symbol)
            .map(|position| self.conformances().at(position))
    }

    /*
        The value identity of an implementation about to join the table.
        Selection rows and instantiated trait defaults depend only on the
        schema application and the selected operations, so unused binders
        drop out and constructors of the same schema application and rows
        share one canonical representative (with binders reordered into
        schema first-appearance order). Every form this walk does not read
        counts as a use, and inline or synthesized rows keep their own
        declaration identity.
    */
    pub fn implementation_value_identity<'program>(
        &'program self,
        conformance: &trait_definition::Conformance,
    ) -> trait_definition::ImplementationValueIdentity {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::trait_definition::ConformanceRowSource;
        use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
        let row_is_value_transparent = |source: ConformanceRowSource| {
            matches!(
                source,
                ConformanceRowSource::Reference | ConformanceRowSource::TraitDefault
            )
        };
        if conformance
            .rows
            .iter()
            .any(|row| !row_is_value_transparent(row.source))
            || self
                .trait_definition_by_symbol(conformance.trait_symbol)
                .is_some_and(|trait_def| trait_def.has_value_fields(self))
        {
            return Default::default();
        }
        /*
            One entry per node of the schema application in written order,
            with the conformance's own lifetime and type/const binders
            alpha-renamed by their first appearance in the schema. Two
            constructors share a canonical value shape iff their shapes are
            equal.
        */
        #[derive(PartialEq, Eq)]
        enum Shape<'program> {
            Declared(symbols::SymbolHandle),
            Parameter(usize),
            Lifetime(usize),
            Primitive(&'program str),
            Integer(bignum::BigInt),
            Reference(language_core::ReferenceAccess),
            Generic(symbols::SymbolHandle, usize, usize),
            Slice,
            Unit,
        }
        struct Uses<'program, 'conformance> {
            program: &'program TypedTrees,
            conformance: &'conformance trait_definition::Conformance,
            seen_lifetimes: Vec<u32>,
            seen_parameters: Vec<u32>,
            shape: Vec<Shape<'program>>,
            closed: bool,
        }
        impl<'program, 'conformance> Uses<'program, 'conformance> {
            fn record_lifetime(&mut self, ordinal: u32) -> usize {
                if let Some(position) = self.seen_lifetimes.iter().position(|seen| *seen == ordinal)
                {
                    position
                } else {
                    let position = self.seen_lifetimes.len();
                    self.seen_lifetimes.push(ordinal);
                    position
                }
            }

            fn record_lifetime_name(&mut self, name: &str) {
                if let Some(ordinal) = self
                    .conformance
                    .lifetime_parameters
                    .iter()
                    .position(|lifetime| lifetime.as_str() == name)
                {
                    let canonical = self.record_lifetime(ordinal as u32);
                    self.shape.push(Shape::Lifetime(canonical));
                } else {
                    self.closed = false;
                }
            }

            fn record_parameter(&mut self, ordinal: u32) -> usize {
                if let Some(position) = self
                    .seen_parameters
                    .iter()
                    .position(|seen| *seen == ordinal)
                {
                    position
                } else {
                    let position = self.seen_parameters.len();
                    self.seen_parameters.push(ordinal);
                    position
                }
            }

            fn read_symbol(&mut self, symbol: symbols::SymbolHandle, name: &'program str) {
                if symbol.is_valid() {
                    if let Some(ordinal) = self
                        .program
                        .data_type_parameters
                        .span_or_empty(self.conformance.type_parameters)
                        .iter()
                        .position(|parameter| parameter.symbol == symbol)
                    {
                        let canonical = self.record_parameter(ordinal as u32);
                        self.shape.push(Shape::Parameter(canonical));
                    } else {
                        self.shape.push(Shape::Declared(symbol));
                    }
                } else {
                    self.shape.push(Shape::Primitive(name));
                }
            }

            fn read(&mut self, reference: TypeReferenceHandle) {
                if !self.closed {
                    return;
                }
                match self.program.type_reference_table.type_reference(reference) {
                    TypeReferenceNode::Named { symbol, name } => {
                        self.read_symbol(*symbol, name.as_str());
                    }
                    TypeReferenceNode::Slice { element_type } => {
                        self.shape.push(Shape::Slice);
                        self.read(*element_type);
                    }
                    TypeReferenceNode::Reference {
                        referee,
                        access,
                        lifetime,
                    } => {
                        self.shape.push(Shape::Reference(*access));
                        if let Some(name) = lifetime {
                            self.record_lifetime_name(name.as_str());
                        } else {
                            self.closed = false;
                        }
                        self.read(*referee);
                    }
                    TypeReferenceNode::Generic {
                        base_symbol,
                        lifetime_arguments,
                        arguments,
                        ..
                    } => {
                        let handles = self.program.type_reference_handles(*arguments);
                        self.shape.push(Shape::Generic(
                            *base_symbol,
                            lifetime_arguments.len(),
                            handles.len(),
                        ));
                        for lifetime in lifetime_arguments {
                            self.record_lifetime_name(lifetime.as_str());
                            if !self.closed {
                                return;
                            }
                        }
                        for argument in handles {
                            self.read(*argument);
                            if !self.closed {
                                return;
                            }
                        }
                    }
                    TypeReferenceNode::ConstExpression(expression) => {
                        if !self
                            .program
                            .expression_table
                            .expression_is_valid(*expression)
                        {
                            self.closed = false;
                            return;
                        }
                        match self.program.expression_table.expression(*expression) {
                            ExpressionNode::Integer(literal) => {
                                if let Some(value) = literal.value_bignum() {
                                    self.shape.push(Shape::Integer(value));
                                } else {
                                    self.closed = false;
                                }
                            }
                            ExpressionNode::Name(path) if path.symbol.is_valid() => {
                                self.read_symbol(path.symbol, "");
                            }
                            _ => self.closed = false,
                        }
                    }
                    TypeReferenceNode::Unit => self.shape.push(Shape::Unit),
                    TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Callable { .. } => self.closed = false,
                }
            }
        }
        struct UsesResult<'program> {
            seen_lifetimes: Vec<u32>,
            seen_parameters: Vec<u32>,
            shape: Vec<Shape<'program>>,
            closed: bool,
        }
        let uses = |conformance: &trait_definition::Conformance| -> UsesResult<'program> {
            let mut uses = Uses {
                program: self,
                conformance,
                seen_lifetimes: Vec::new(),
                seen_parameters: Vec::new(),
                shape: Vec::new(),
                closed: true,
            };
            for &ordinal in &conformance.trait_lifetime_arguments {
                if (ordinal as usize) < conformance.lifetime_parameters.len() {
                    let canonical = uses.record_lifetime(ordinal);
                    uses.shape.push(Shape::Lifetime(canonical));
                } else {
                    uses.closed = false;
                    break;
                }
            }
            if uses.closed {
                for argument in self.type_reference_handles(conformance.arguments) {
                    uses.read(*argument);
                    if !uses.closed {
                        break;
                    }
                }
            }
            UsesResult {
                seen_lifetimes: uses.seen_lifetimes,
                seen_parameters: uses.seen_parameters,
                shape: uses.shape,
                closed: uses.closed,
            }
        };
        let own = uses(conformance);
        if !own.closed {
            return Default::default();
        }
        let mut unused_lifetimes = vec![true; conformance.lifetime_parameters.len()];
        for &ordinal in &own.seen_lifetimes {
            if let Some(slot) = unused_lifetimes.get_mut(ordinal as usize) {
                *slot = false;
            }
        }
        let parameter_count = self
            .data_type_parameters
            .span_or_empty(conformance.type_parameters)
            .len();
        let mut unused_parameters = vec![true; parameter_count];
        for &ordinal in &own.seen_parameters {
            if let Some(slot) = unused_parameters.get_mut(ordinal as usize) {
                *slot = false;
            }
        }
        let rows_match = |left: &trait_definition::ConformanceRow,
                          right: &trait_definition::ConformanceRow| {
            left.source == right.source
                && left.declaring_trait == right.declaring_trait
                && left.requirement == right.requirement
                && match left.source {
                    ConformanceRowSource::Reference => {
                        left.realization_machine == right.realization_machine
                            && left.realization_state == right.realization_state
                    }
                    ConformanceRowSource::TraitDefault => true,
                    ConformanceRowSource::Inline | ConformanceRowSource::Synthesized => false,
                }
        };
        let representative =
            self.conformances()
                .iter()
                .find(|earlier| {
                    let known = &earlier.value_identity;
                    !known.representative.is_valid()
                        && known.canonicalized
                        && earlier.trait_symbol == conformance.trait_symbol
                        && known.canonical_lifetime_order.len() == own.seen_lifetimes.len()
                        && known.canonical_parameter_order.len() == own.seen_parameters.len()
                        && earlier.rows.len() == conformance.rows.len()
                        && conformance
                            .rows
                            .iter()
                            .all(|right| earlier.rows.iter().any(|left| rows_match(left, right)))
                        && earlier.rows.iter().all(|left| {
                            conformance.rows.iter().any(|right| rows_match(left, right))
                        })
                        && {
                            let earlier = uses(earlier);
                            earlier.closed && earlier.shape == own.shape
                        }
                })
                .map_or_else(symbols::SymbolHandle::invalid, |earlier| earlier.symbol);
        trait_definition::ImplementationValueIdentity {
            representative,
            canonicalized: true,
            unused_lifetimes,
            unused_parameters,
            canonical_lifetime_order: own.seen_lifetimes,
            canonical_parameter_order: own.seen_parameters,
        }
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

    /// For a canonicalized implementation, the ordinals of its lifetime binders
    /// in schema first-appearance order.
    pub fn implementation_canonical_lifetime_order(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&[u32]> {
        self.implementation_value_identity_of(symbol)
            .filter(|identity| identity.canonicalized)
            .map(|identity| identity.canonical_lifetime_order.as_slice())
    }

    /// For a canonicalized implementation, the ordinals of its type/const
    /// binders in schema first-appearance order.
    pub fn implementation_canonical_parameter_order(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<&[u32]> {
        self.implementation_value_identity_of(symbol)
            .filter(|identity| identity.canonicalized)
            .map(|identity| identity.canonical_parameter_order.as_slice())
    }

    /// True when `symbol` is a canonicalized implementation whose resulting
    /// value does not depend on any of its own constructor binders.
    pub fn implementation_is_closed_value(&self, symbol: symbols::SymbolHandle) -> bool {
        self.implementation_value_identity_of(symbol)
            .is_some_and(|identity| {
                identity.canonicalized
                    && identity.canonical_lifetime_order.is_empty()
                    && identity.canonical_parameter_order.is_empty()
            })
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
        trait_fields(trait_definition: trait_definition::TraitDefinition)
            -> rows[data::DataField] = trait_fields.fields
            [push_trait_field];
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
            .find(|machine| machine.name.as_str() == name)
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

    #[cfg(test)]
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
        if let Some((trait_index, signature_index)) = self.trait_signature_position(symbol) {
            let trait_definition = self.traits().at(trait_index);
            let signature = self
                .trait_machine_signatures(trait_definition)
                .at(signature_index);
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
    pub fn machine_mut(&mut self, position: usize) -> crate::source_state::MachineMut<'_> {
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
        let mut nearer_names: Vec<&'program str> = Vec::new();
        let mut enclosing = machine.symbol;
        let mut visited = Vec::new();
        loop {
            if let Some(parameter) = parameters
                .iter()
                .find(|parameter| parameter.symbol == symbol)
            {
                if nearer_names.contains(&parameter.name.as_str()) {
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
        self.data_type_parameters
            .handles_for_symbol(symbol)
            .iter()
            .find_map(|handle| {
                let parameter = self.data_type_parameters.get(*handle);
                let data::TypeParameterKind::Machine { contract } = &parameter.kind else {
                    return None;
                };
                self.machine_parameter_contract_view(contract)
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
        let mut found = None;
        for handle in self.data_type_parameters.handles_for_symbol(symbol) {
            if !self.data_type_parameters.is_valid(*handle) {
                return None;
            }
            let parameter = self.data_type_parameters.get(*handle);
            let data::TypeParameterKind::Proof { contract } = &parameter.kind else {
                return None;
            };
            if found.is_some_and(|previous| previous != contract.as_ref()) {
                return None;
            }
            found = Some(contract.as_ref());
        }
        found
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
        use crate::source_state::spelled_declarations::roster_offset;
        if !state_symbol.is_valid() {
            return None;
        }
        let candidates = self.tables.machine_states.handles_for_symbol(state_symbol);
        if candidates.is_empty() {
            return None;
        }
        let machine_roster = self.roots.machines;
        let live_machines = self.tables.machines.span_or_empty(machine_roster).len() as u32;
        if live_machines == 0 {
            return None;
        }
        let symbol = self.symbols.get(state_symbol);
        let parent = symbol.parent;
        let parent_machine_position = self.machine_position_by_symbol(parent);
        let may_name_other = self.may_name_stored_state(symbol);
        if parent_machine_position.is_none() && !may_name_other {
            return None;
        }
        let mut min_other: Option<(u32, &machine::Machine)> = None;
        for &state_handle in candidates {
            for &machine_handle in self.tables.machines.machines_owning_state(state_handle) {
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
                if roster_offset(machine.states, live_states, state_handle).is_none() {
                    continue;
                }
                if parent_machine_position == Some(machine_offset as usize) {
                    return Some(machine);
                }
                if may_name_other
                    && machine.symbol != parent
                    && min_other.is_none_or(|(best, _)| machine_offset < best)
                {
                    min_other = Some((machine_offset, machine));
                }
            }
        }
        min_other.map(|(_, machine)| machine)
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
                    contract: MachineParameterContract::Structural(Box::new(StateSignature {
                        symbol: contract_symbol,
                        ..StateSignature::default()
                    })),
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
        program
            .data_type_parameters
            .mutate_handle(parameter, |row| row.symbol = replacement);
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
