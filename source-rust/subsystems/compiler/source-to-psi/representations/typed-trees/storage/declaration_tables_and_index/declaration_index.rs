use crate::source_state::{constant::ConstDeclaration, data, machine};
use symbols::SymbolHandle;

pub(crate) mod operator_spellings {
    use crate::source_state::TypedTrees;
    use crate::source_state::domain::DomainDefinition;
    use crate::source_state::operator::OperatorDefinition;
    use crate::source_state::spelled_declarations::roster_offset;
    use arena::Handle;
    use language_core::OperatorSpelling;

    #[derive(Clone, Copy)]
    pub(crate) enum OperatorSpellingRow {
        Root(Handle<OperatorDefinition>),
        Domain {
            operator: Handle<OperatorDefinition>,
            domain: Handle<DomainDefinition>,
        },
    }

    impl TypedTrees {
        pub(crate) fn operator_spelling_rows(
            &self,
            spelling: OperatorSpelling,
        ) -> Vec<OperatorSpellingRow> {
            let candidates = self.tables.operators.handles_for_spelling(spelling);
            if candidates.is_empty() {
                return Vec::new();
            }
            let mut rows = Vec::with_capacity(candidates.len());
            for span in [self.roots.operators, self.roots.machine_token_bindings] {
                let live_len = self.tables.operators.span_or_empty(span).len() as u32;
                if live_len == 0 {
                    continue;
                }
                for &handle in candidates {
                    if roster_offset(span, live_len, handle).is_some() {
                        rows.push(OperatorSpellingRow::Root(handle));
                    }
                }
            }
            let domain_roster = self.roots.domain_definitions;
            let live_domains = self
                .tables
                .domain_definitions
                .span_or_empty(domain_roster)
                .len() as u32;
            if live_domains > 0 {
                let mut domain_rows: Vec<(
                    u32,
                    u32,
                    Handle<OperatorDefinition>,
                    Handle<DomainDefinition>,
                )> = Vec::new();
                for &operator in candidates {
                    for &domain_handle in self
                        .tables
                        .domain_definitions
                        .domains_owning_operator(operator)
                    {
                        let Some(domain_offset) =
                            roster_offset(domain_roster, live_domains, domain_handle)
                        else {
                            continue;
                        };
                        let domain = self.tables.domain_definitions.get(domain_handle);
                        let live_ops =
                            self.tables.operators.span_or_empty(domain.operators).len() as u32;
                        if let Some(op_offset) = roster_offset(domain.operators, live_ops, operator)
                        {
                            domain_rows.push((domain_offset, op_offset, operator, domain_handle));
                        }
                    }
                }
                if domain_rows.len() > 1 {
                    domain_rows.sort_unstable_by_key(|&(domain_offset, op_offset, _, _)| {
                        (domain_offset, op_offset)
                    });
                }
                rows.reserve(domain_rows.len());
                rows.extend(domain_rows.into_iter().map(|(_, _, operator, domain)| {
                    OperatorSpellingRow::Domain { operator, domain }
                }));
            }
            rows
        }
    }
}
pub(crate) use operator_spellings::OperatorSpellingRow;
pub(crate) mod relationships {

    use crate::source_state::data::DataMember;
    use symbols::SymbolHandle;

    impl crate::source_state::TypedTrees {
        fn data_members_well_formed(&self) -> bool {
            let Some(definitions) = self
                .tables
                .data_definitions
                .span(self.roots.data_definitions)
            else {
                return false;
            };
            if self
                .tables
                .data_definitions
                .member_spans_valid_in(&self.tables.data_members)
                && self
                    .tables
                    .data_members
                    .payload_spans_valid_in(&self.tables.data_payload_fields)
            {
                return true;
            }
            for definition in definitions.iter() {
                let Some(members) = self.tables.data_members.span(definition.members) else {
                    return false;
                };
                for member in members.iter() {
                    if let DataMember::Variant(variant) = member
                        && self
                            .tables
                            .data_payload_fields
                            .span(variant.payload)
                            .is_none()
                    {
                        return false;
                    }
                }
            }
            true
        }

        /// An operation record's named field uses the requirement declaration
        /// itself, not another field with a coincident spelling.
        pub fn is_record_field_declaration(&self, symbol: SymbolHandle) -> bool {
            self.symbols.symbols().nodes().is_valid(symbol)
                && match self.symbols.get(symbol).kind {
                    symbols::SymbolKind::Field => true,
                    symbols::SymbolKind::State => {
                        self.trait_machine_signature(symbol)
                            .is_some_and(|(owner, _)| {
                                self.symbols.get(symbol).parent == owner.symbol
                                    && self.has_data_field_position_for_symbol(symbol)
                            })
                    }
                    _ => false,
                }
        }

        fn visit_data_field_positions_for_symbol(
            &self,
            symbol: SymbolHandle,
            mut visit: impl FnMut(u32, u32, u32) -> std::ops::ControlFlow<()>,
        ) {
            use crate::source_state::spelled_declarations::roster_offset;
            let direct_members = self.tables.data_members.field_handles_for_symbol(symbol);
            let payload_fields = self.tables.data_payload_fields.handles_for_symbol(symbol);
            if direct_members.is_empty() && payload_fields.is_empty() {
                return;
            }
            if !self.data_members_well_formed() {
                return;
            }
            let data_roster = self.roots.data_definitions;
            let live_data = self
                .tables
                .data_definitions
                .span_or_empty(data_roster)
                .len() as u32;
            if live_data == 0 {
                return;
            }
            for &member_handle in direct_members {
                for &data_handle in self
                    .tables
                    .data_definitions
                    .data_definitions_owning_member(member_handle)
                {
                    let Some(data_offset) = roster_offset(data_roster, live_data, data_handle)
                    else {
                        continue;
                    };
                    let definition = self.tables.data_definitions.get(data_handle);
                    let live_members = self
                        .tables
                        .data_members
                        .span_or_empty(definition.members)
                        .len() as u32;
                    if let Some(member_offset) =
                        roster_offset(definition.members, live_members, member_handle)
                        && visit(data_offset, member_offset, u32::MAX).is_break()
                    {
                        return;
                    }
                }
            }
            for &payload_handle in payload_fields {
                for &member_handle in self
                    .tables
                    .data_members
                    .variants_owning_payload(payload_handle)
                {
                    let DataMember::Variant(variant) = self.tables.data_members.get(member_handle)
                    else {
                        continue;
                    };
                    let live_payloads = self
                        .tables
                        .data_payload_fields
                        .span_or_empty(variant.payload)
                        .len() as u32;
                    let Some(payload_offset) =
                        roster_offset(variant.payload, live_payloads, payload_handle)
                    else {
                        continue;
                    };
                    for &data_handle in self
                        .tables
                        .data_definitions
                        .data_definitions_owning_member(member_handle)
                    {
                        let Some(data_offset) = roster_offset(data_roster, live_data, data_handle)
                        else {
                            continue;
                        };
                        let definition = self.tables.data_definitions.get(data_handle);
                        let live_members = self
                            .tables
                            .data_members
                            .span_or_empty(definition.members)
                            .len() as u32;
                        if let Some(member_offset) =
                            roster_offset(definition.members, live_members, member_handle)
                            && visit(data_offset, member_offset, payload_offset).is_break()
                        {
                            return;
                        }
                    }
                }
            }
        }

        fn has_data_field_position_for_symbol(&self, symbol: SymbolHandle) -> bool {
            let mut found = false;
            self.visit_data_field_positions_for_symbol(symbol, |_, _, _| {
                found = true;
                std::ops::ControlFlow::Break(())
            });
            found
        }

        pub fn data_field_positions_for_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Vec<(u32, u32, u32)> {
            let mut positions = Vec::new();
            self.visit_data_field_positions_for_symbol(
                symbol,
                |data_offset, member_offset, payload_offset| {
                    positions.push((data_offset, member_offset, payload_offset));
                    std::ops::ControlFlow::Continue(())
                },
            );
            if positions.len() > 1 {
                positions.sort_unstable();
                positions.dedup();
            }
            positions
        }

        /// Borrow the sole declaration of an exact field, including case
        /// payloads. Duplicate rows cannot select a constructor's type.
        /// An inherited trait requirement may appear in both its declaring
        /// trait's operation record and a child trait's operation record with
        /// the exact same field declaration; return that shared declaration.
        pub fn unique_declared_field_by_symbol(
            &self,
            symbol: SymbolHandle,
        ) -> Option<&crate::source_state::data::DataField> {
            if !self.symbols.symbols().nodes().is_valid(symbol) {
                return None;
            }
            let symbol_entry = self.symbols.get(symbol);
            let is_state_requirement = match symbol_entry.kind {
                symbols::SymbolKind::Field => false,
                symbols::SymbolKind::State => {
                    if !self
                        .trait_machine_signature(symbol)
                        .is_some_and(|(owner, _)| symbol_entry.parent == owner.symbol)
                    {
                        return None;
                    }
                    true
                }
                _ => return None,
            };
            let data_definitions = self
                .tables
                .data_definitions
                .span(self.roots.data_definitions)?;
            let field_at = |(data, member, payload): (u32, u32, u32)| {
                let definition = data_definitions.get(data as usize)?;
                let member = self
                    .tables
                    .data_members
                    .span(definition.members)?
                    .get(member as usize)?;
                if payload == u32::MAX {
                    member.as_field()
                } else {
                    self.tables
                        .data_payload_fields
                        .span(member.as_variant()?.payload)?
                        .get(payload as usize)
                }
            };
            let mut best: Option<((u32, u32, u32), &crate::source_state::data::DataField)> = None;
            let mut invalid = false;
            self.visit_data_field_positions_for_symbol(
                symbol,
                |data_offset, member_offset, payload_offset| {
                    let pos = (data_offset, member_offset, payload_offset);
                    match best {
                        None => {
                            let Some(field) = field_at(pos) else {
                                invalid = true;
                                return std::ops::ControlFlow::Break(());
                            };
                            best = Some((pos, field));
                        }
                        Some((best_pos, canonical)) => {
                            if pos == best_pos {
                                return std::ops::ControlFlow::Continue(());
                            }
                            if !is_state_requirement {
                                invalid = true;
                                return std::ops::ControlFlow::Break(());
                            }
                            let Some(other) = field_at(pos) else {
                                invalid = true;
                                return std::ops::ControlFlow::Break(());
                            };
                            if other.symbol != canonical.symbol
                                || other.identity != canonical.identity
                                || other.relevance != canonical.relevance
                            {
                                invalid = true;
                                return std::ops::ControlFlow::Break(());
                            }
                            if pos < best_pos {
                                best = Some((pos, other));
                            }
                        }
                    }
                    std::ops::ControlFlow::Continue(())
                },
            );
            if invalid {
                return None;
            }
            best.map(|(_, field)| field)
        }

        pub fn data_variant_position_for_symbol(&self, symbol: SymbolHandle) -> Option<(u32, u32)> {
            use crate::source_state::spelled_declarations::roster_offset;
            let variants = self.tables.data_members.variant_handles_for_symbol(symbol);
            if variants.is_empty() {
                return None;
            }
            if !self.data_members_well_formed() {
                return None;
            }
            let data_roster = self.roots.data_definitions;
            let live_data = self
                .tables
                .data_definitions
                .span_or_empty(data_roster)
                .len() as u32;
            if live_data == 0 {
                return None;
            }
            let mut best: Option<(u32, u32)> = None;
            for &member_handle in variants {
                for &data_handle in self
                    .tables
                    .data_definitions
                    .data_definitions_owning_member(member_handle)
                {
                    let Some(data_offset) = roster_offset(data_roster, live_data, data_handle)
                    else {
                        continue;
                    };
                    let definition = self.tables.data_definitions.get(data_handle);
                    let live_members = self
                        .tables
                        .data_members
                        .span_or_empty(definition.members)
                        .len() as u32;
                    let Some(member_offset) =
                        roster_offset(definition.members, live_members, member_handle)
                    else {
                        continue;
                    };
                    let pair = (data_offset, member_offset);
                    if best.is_none_or(|current| pair < current) {
                        best = Some(pair);
                    }
                }
            }
            best
        }
    }
}
impl crate::source_state::TypedTrees {
    pub(crate) fn closed_requirement_signature(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&crate::source_state::callable_applications::AppliedCallableSignature> {
        let handle = self
            .applied_callable_signatures
            .first_requirement_instance(symbol)?;
        Some(self.applied_callable_signatures.get(handle))
    }
}
impl crate::source_state::TypedTrees {
    pub fn machine_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
        if !symbol.is_valid() {
            return None;
        }
        self.tables
            .machines
            .first_position_for_symbol(self.roots.machines, symbol)
            .map(|position| position as usize)
    }

    pub fn machine_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<u32> {
        self.tables
            .machines
            .positions_for_symbol(self.roots.machines, symbol)
    }

    pub fn machine_by_symbol(&self, symbol: SymbolHandle) -> Option<&machine::Machine> {
        self.machine_position_by_symbol(symbol)
            .map(|position| self.machines().at(position))
    }

    pub fn machine_declaration_for_lexical_scope(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&machine::Machine> {
        if !symbol.is_valid() {
            return None;
        }
        if let Some(machine) = self.machine_by_symbol(symbol) {
            return Some(machine);
        }
        self.tables.machines.retained_declaration(symbol)
    }

    /// Follow the authored machine nesting, including for a specialized body
    /// whose executable symbol lives outside its template's lexical scope.
    pub fn enclosing_machines(
        &self,
        caller: symbols::SymbolHandle,
    ) -> impl Iterator<Item = &machine::Machine> {
        let mut owner = caller;
        let mut visited_inline = [owner; 4];
        let mut visited_inline_len = 1usize;
        let mut visited_overflow: Vec<SymbolHandle> = Vec::new();
        std::iter::from_fn(move || {
            owner = self.declaration_scope_parent(owner);
            if !owner.is_valid()
                || visited_inline[..visited_inline_len].contains(&owner)
                || visited_overflow.contains(&owner)
            {
                return None;
            }
            let declaration = self.machine_declaration_for_lexical_scope(owner)?;
            if visited_inline_len < visited_inline.len() {
                visited_inline[visited_inline_len] = owner;
                visited_inline_len += 1;
            } else {
                visited_overflow.push(owner);
            }
            Some(declaration)
        })
        .fuse()
    }

    #[cfg(test)]
    pub fn state_position_by_symbol(
        &self,
        machine: SymbolHandle,
        state: SymbolHandle,
    ) -> Option<usize> {
        if !machine.is_valid() || !state.is_valid() {
            return None;
        }
        let machines = self.machines();
        let mut found: Option<(u32, u32)> = None;
        self.visit_state_positions_for_symbol(state, |machine_position, state_position| {
            let candidate = (machine_position, state_position);
            if found.is_none_or(|best| candidate < best)
                && machines.at(machine_position as usize).symbol == machine
            {
                found = Some(candidate);
            }
        });
        found.map(|(_, state_position)| state_position as usize)
    }

    fn visit_state_positions_for_symbol_until(
        &self,
        symbol: SymbolHandle,
        mut visit: impl FnMut(u32, u32) -> std::ops::ControlFlow<()>,
    ) {
        use crate::source_state::spelled_declarations::roster_offset;
        let candidates = self.tables.machine_states.handles_for_symbol(symbol);
        if candidates.is_empty() {
            return;
        }
        let machine_roster = self.roots.machines;
        let live_machines = self.tables.machines.span_or_empty(machine_roster).len() as u32;
        if live_machines == 0 {
            return;
        }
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
                if let Some(state_offset) = roster_offset(machine.states, live_states, state_handle)
                    && visit(machine_offset, state_offset).is_break()
                {
                    return;
                }
            }
        }
    }

    pub(crate) fn visit_state_positions_for_symbol(
        &self,
        symbol: SymbolHandle,
        mut visit: impl FnMut(u32, u32),
    ) {
        self.visit_state_positions_for_symbol_until(symbol, |machine_offset, state_offset| {
            visit(machine_offset, state_offset);
            std::ops::ControlFlow::Continue(())
        });
    }

    pub(crate) fn state_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<(u32, u32)> {
        let mut positions = Vec::new();
        self.visit_state_positions_for_symbol(symbol, |machine_offset, state_offset| {
            positions.push((machine_offset, state_offset));
        });
        if positions.len() > 1 {
            positions.sort_unstable();
            positions.dedup();
        }
        positions
    }

    pub fn machine_by_own_or_state_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&machine::Machine> {
        let direct = self
            .tables
            .machines
            .first_position_for_symbol(self.roots.machines, symbol);
        if direct == Some(0) {
            return Some(self.machines().at(0));
        }
        let mut containing: Option<u32> = None;
        self.visit_state_positions_for_symbol(symbol, |machine_position, _| {
            if containing.is_none_or(|best| machine_position < best) {
                containing = Some(machine_position);
            }
        });
        let position = match (direct, containing) {
            (Some(direct), Some(containing)) => direct.min(containing),
            (direct, containing) => direct.or(containing)?,
        };
        Some(self.machines().at(position as usize))
    }

    pub fn machine_by_entry_state_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(&machine::Machine, &crate::source_state::state::State)> {
        let mut machine_position: Option<u32> = None;
        self.visit_state_positions_for_symbol(symbol, |machine_offset, state_offset| {
            if state_offset == 0 && machine_position.is_none_or(|best| machine_offset < best) {
                machine_position = Some(machine_offset);
            }
        });
        let machine = self.machines().at(machine_position? as usize);
        Some((machine, self.machine_states(machine).at(0)))
    }

    pub fn unique_machine_by_entry_state_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(&machine::Machine, &crate::source_state::state::State)> {
        let mut unique: Option<u32> = None;
        let mut duplicate = false;
        self.visit_state_positions_for_symbol_until(symbol, |machine_offset, state_offset| {
            if state_offset == 0 {
                match unique {
                    None => unique = Some(machine_offset),
                    Some(existing) if existing == machine_offset => {}
                    Some(_) => {
                        duplicate = true;
                        return std::ops::ControlFlow::Break(());
                    }
                }
            }
            std::ops::ControlFlow::Continue(())
        });
        let machine_position = (!duplicate).then_some(unique).flatten()?;
        let machine = self.machines().at(machine_position as usize);
        Some((machine, self.machine_states(machine).at(0)))
    }

    pub fn data_type_parameter_by_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&data::TypeParameter> {
        let handle = self.data_type_parameter_handle_by_symbol(symbol)?;
        Some(self.data_type_parameters.get(handle))
    }

    pub fn data_type_parameter_handle_by_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<arena::Handle<data::TypeParameter>> {
        self.data_type_parameters
            .handles_for_symbol(symbol)
            .last()
            .copied()
    }

    pub fn first_data_type_parameter_by_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&data::TypeParameter> {
        let handle = self
            .data_type_parameters
            .handles_for_symbol(symbol)
            .first()
            .copied()?;
        Some(self.data_type_parameters.get(handle))
    }

    pub fn data_definition_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
        self.tables
            .data_definitions
            .first_position_for_symbol(self.roots.data_definitions, symbol)
    }

    pub fn data_definition_by_symbol(&self, symbol: SymbolHandle) -> Option<&data::DataDefinition> {
        self.data_definition_position_by_symbol(symbol)
            .map(|position| self.data_definitions().at(position))
    }

    /// A toolchain Build declaration is identified by its resolved symbol and
    /// source owner. User declarations can have the same unqualified name.
    pub fn is_exact_toolchain_build_prelude_data(
        &self,
        symbol: SymbolHandle,
        expected_name: &str,
    ) -> bool {
        self.symbols.is_build_prelude_symbol(symbol)
            && self
                .data_definition_by_symbol(symbol)
                .is_some_and(|definition| definition.name.as_str() == expected_name)
    }

    pub fn unique_data_definition_by_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<&data::DataDefinition> {
        let position = self
            .tables
            .data_definitions
            .unique_position_for_symbol(self.roots.data_definitions, symbol)?;
        self.data_definitions().get(position)
    }

    #[cfg(test)]
    pub fn data_definition_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<u32> {
        self.tables
            .data_definitions
            .positions_for_symbol(self.roots.data_definitions, symbol)
    }

    pub fn data_definition_positions_for_name(&self, name: &str) -> Vec<u32> {
        self.tables
            .data_definitions
            .positions_for_name(self.roots.data_definitions, name)
    }

    pub fn const_declaration_handle_by_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> arena::Handle<ConstDeclaration> {
        let declarations = self.roots.const_declarations;
        self.tables
            .const_declarations
            .first_position_for_symbol(declarations, symbol)
            .map(|position| declarations.handle_at(position as u32))
            .unwrap_or_default()
    }

    pub fn const_declaration_by_symbol(&self, symbol: SymbolHandle) -> Option<&ConstDeclaration> {
        let handle = self.const_declaration_handle_by_symbol(symbol);
        handle
            .is_valid()
            .then(|| self.tables.const_declarations.get(handle))
    }

    pub fn const_declaration_for_evaluation_entry(
        &self,
        entry: SymbolHandle,
    ) -> Option<&ConstDeclaration> {
        use crate::source_state::spelled_declarations::roster_offset;
        if !entry.is_valid() {
            return None;
        }
        let declarations = self.const_declarations();
        let live_len = declarations.len() as u32;
        if live_len == 0 {
            return None;
        }
        let mut best: Option<u32> = None;
        for &machine_handle in self.tables.machines.handles_for_symbol(entry) {
            for &const_handle in self
                .tables
                .const_declarations
                .handles_for_evaluation_entry(machine_handle)
            {
                if let Some(offset) =
                    roster_offset(self.roots.const_declarations, live_len, const_handle)
                    && best.is_none_or(|current| offset < current)
                {
                    best = Some(offset);
                }
            }
        }
        declarations.get(best? as usize)
    }

    pub fn domain_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
        self.tables
            .domain_definitions
            .first_position_for_symbol(self.roots.domain_definitions, symbol)
    }

    pub fn trait_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
        self.tables
            .traits
            .first_position_for_symbol(self.roots.traits, symbol)
    }

    pub fn conformance_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
        self.tables
            .conformances
            .first_position_for_symbol(self.roots.conformances, symbol)
    }

    pub fn proposition_position_by_symbol(&self, symbol: SymbolHandle) -> Option<usize> {
        self.tables
            .propositions
            .first_position_for_symbol(self.roots.propositions, symbol)
    }

    pub fn mathematical_definition_position_by_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Option<usize> {
        self.tables
            .mathematical_definitions
            .first_position_for_symbol(self.roots.mathematical_definitions, symbol)
    }

    pub fn trait_signature_position(&self, symbol: SymbolHandle) -> Option<(usize, usize)> {
        use crate::source_state::spelled_declarations::roster_offset;
        let candidates = self
            .tables
            .trait_machine_signatures
            .handles_for_symbol(symbol);
        if candidates.is_empty() {
            return None;
        }
        let trait_roster = self.roots.traits;
        let live_traits = self.tables.traits.span_or_empty(trait_roster).len() as u32;
        if live_traits == 0 {
            return None;
        }
        let mut best: Option<(u32, u32)> = None;
        for &sig_handle in candidates {
            for &trait_handle in self.tables.traits.traits_owning_signature(sig_handle) {
                let Some(trait_offset) = roster_offset(trait_roster, live_traits, trait_handle)
                else {
                    continue;
                };
                let trait_def = self.tables.traits.get(trait_handle);
                let live_sigs = self
                    .tables
                    .trait_machine_signatures
                    .span_or_empty(trait_def.machines)
                    .len() as u32;
                let Some(sig_offset) = roster_offset(trait_def.machines, live_sigs, sig_handle)
                else {
                    continue;
                };
                let pair = (trait_offset, sig_offset);
                if best.is_none_or(|current| pair < current) {
                    best = Some(pair);
                }
            }
        }
        best.map(|(trait_offset, sig_offset)| (trait_offset as usize, sig_offset as usize))
    }

    pub fn domain_positions_for_symbol(&self, symbol: SymbolHandle) -> Vec<usize> {
        self.tables
            .domain_definitions
            .positions_for_symbol(self.roots.domain_definitions, symbol)
    }

    pub fn domain_positions_for_relative_spelling(&self, spelling: &str) -> Vec<usize> {
        self.tables
            .domain_definitions
            .positions_for_relative_spelling(self.roots.domain_definitions, spelling)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::types::TypeReferenceHandle;
    use symbols::SymbolHandle;

    fn parameter(symbol: SymbolHandle, kind: TypeParameterKind) -> TypeParameter {
        TypeParameter {
            symbol,
            kind,
            ..TypeParameter::default()
        }
    }

    #[test]
    fn constant_lookup_follows_its_roster_and_the_current_entry_machine() {
        use crate::source_state::{constant::ConstDeclaration, machine::Machine};

        let symbol = SymbolHandle::from_parts(21, 1);
        let entry = SymbolHandle::from_parts(22, 1);
        let replacement = SymbolHandle::from_parts(23, 1);
        let second_entry = SymbolHandle::from_parts(24, 1);
        let mut program = TypedTrees::default();
        let machine = program.tables.machines.insert(Machine {
            symbol: entry,
            ..Default::default()
        });
        let second_machine = program.tables.machines.insert(Machine {
            symbol: second_entry,
            ..Default::default()
        });
        let mut roster = arena::HandleSpan::empty();
        for is_public in [false, true] {
            program.tables.const_declarations.append_to_span(
                &mut roster,
                ConstDeclaration {
                    symbol,
                    evaluation_entry: machine,
                    is_public,
                    ..Default::default()
                },
            );
        }
        program.roots.const_declarations = roster;
        assert_eq!(
            program.const_declaration_handle_by_symbol(symbol),
            roster.handle_at(0)
        );
        let mut edited_machine = program.clone();
        edited_machine.tables.machines.get_mut(machine).symbol = replacement;
        assert!(
            edited_machine
                .const_declaration_for_evaluation_entry(replacement)
                .is_some()
        );
        assert!(
            !program
                .const_declaration_by_symbol(symbol)
                .unwrap()
                .is_public
        );
        let next_generation =
            SymbolHandle::from_parts(symbol.arena_index(), symbol.generation() + 1);
        assert!(
            !program
                .const_declaration_handle_by_symbol(next_generation)
                .is_valid()
        );
        assert!(
            program
                .const_declaration_by_symbol(next_generation)
                .is_none()
        );
        assert!(
            !program
                .const_declaration_for_evaluation_entry(entry)
                .unwrap()
                .is_public
        );

        let mut fork = program.clone();
        fork.tables
            .const_declarations
            .get_mut(roster.handle_at(0))
            .symbol = replacement;
        fork.tables.machines.get_mut(machine).symbol = replacement;
        assert!(fork.const_declaration_by_symbol(symbol).unwrap().is_public);
        assert_eq!(
            fork.const_declaration_handle_by_symbol(symbol),
            roster.handle_at(1)
        );
        assert!(fork.const_declaration_for_evaluation_entry(entry).is_none());
        assert_eq!(
            fork.const_declaration_for_evaluation_entry(replacement)
                .unwrap()
                .symbol,
            replacement
        );
        assert_eq!(
            program
                .const_declaration_for_evaluation_entry(entry)
                .unwrap()
                .symbol,
            symbol
        );

        // Retargeting evaluation_entry reindexes the constant immediately.
        fork.tables
            .const_declarations
            .get_mut(roster.handle_at(0))
            .evaluation_entry = second_machine;
        assert_eq!(
            fork.const_declaration_for_evaluation_entry(second_entry)
                .unwrap()
                .symbol,
            replacement
        );
        assert!(
            fork.const_declaration_for_evaluation_entry(replacement)
                .unwrap()
                .is_public
        );

        fork.roots.const_declarations = arena::HandleSpan::empty();
        assert!(
            !fork
                .const_declaration_handle_by_symbol(replacement)
                .is_valid()
        );
        assert!(fork.const_declaration_by_symbol(replacement).is_none());
        assert!(
            fork.const_declaration_for_evaluation_entry(replacement)
                .is_none()
        );
    }

    /// The call-target index is keyed on every input it reads, so a warmed index
    /// agrees with a cold rebuild after its trait storage is replaced at the same
    /// row count, after a same-length symbol edit and after a roster generation
    /// change. Statement edits are not inputs, so they keep the warmed index.
    #[test]
    fn trait_lookup_follows_storage_generation_and_same_length_edits() {
        use crate::source_state::signature::StateSignature;
        use crate::source_state::trait_definition::TraitDefinition;
        let first = SymbolHandle::from_parts(21, 1);
        let second = SymbolHandle::from_parts(22, 1);
        let replaced = SymbolHandle::from_parts(23, 1);
        let sig_a = SymbolHandle::from_parts(31, 1);
        let sig_b = SymbolHandle::from_parts(32, 1);
        let trait_row = |symbol, machines| TraitDefinition {
            symbol,
            machines,
            ..TraitDefinition::default()
        };
        let mut program = TypedTrees::default();
        let sig_span = program.tables.trait_machine_signatures.insert_many([
            StateSignature {
                symbol: sig_a,
                ..StateSignature::default()
            },
            StateSignature {
                symbol: sig_b,
                ..StateSignature::default()
            },
        ]);
        let mut roster = arena::HandleSpan::empty();
        program
            .tables
            .traits
            .append_to_span(&mut roster, trait_row(first, arena::HandleSpan::empty()));
        program
            .tables
            .traits
            .append_to_span(&mut roster, trait_row(second, sig_span));
        program.roots.traits = roster;
        assert_eq!(program.trait_position_by_symbol(first), Some(0));
        assert_eq!(program.trait_position_by_symbol(second), Some(1));
        assert_eq!(program.trait_signature_position(sig_a), Some((1, 0)));
        assert_eq!(program.trait_signature_position(sig_b), Some((1, 1)));

        let mut replacement = arena::Arena::default();
        let mut replacement_roster = arena::HandleSpan::empty();
        replacement.append_to_span(
            &mut replacement_roster,
            trait_row(replaced, arena::HandleSpan::empty()),
        );
        replacement.append_to_span(&mut replacement_roster, trait_row(second, sig_span));
        assert_eq!(replacement_roster, roster);
        program.tables.traits = replacement.into();
        assert_eq!(program.trait_position_by_symbol(first), None);
        assert_eq!(program.trait_position_by_symbol(replaced), Some(0));
        assert_eq!(program.trait_signature_position(sig_b), Some((1, 1)));

        program.tables.traits.get_mut(roster.start()).symbol = first;
        assert_eq!(program.trait_position_by_symbol(first), Some(0));
        assert_eq!(program.trait_position_by_symbol(replaced), None);

        program
            .tables
            .trait_machine_signatures
            .get_mut(sig_span.start())
            .symbol = replaced;
        assert_eq!(program.trait_signature_position(sig_a), None);
        assert_eq!(program.trait_signature_position(replaced), Some((1, 0)));

        let rebased = arena::Arena::from_storage(
            TraitDefinition::default(),
            program.tables.traits.stored_values().cloned().collect(),
            None,
            2,
            true,
        )
        .unwrap();
        program.tables.traits = rebased.into();
        program.roots.traits = arena::HandleSpan::from_parts(
            arena::Handle::from_parts(roster.start().arena_index(), 2),
            roster.count(),
        );
        assert_eq!(program.trait_position_by_symbol(first), Some(0));
        assert_eq!(program.trait_signature_position(sig_b), Some((1, 1)));
    }

    /// Eager data-member queries distinguish roster generations so a stale
    /// generation returns no matches.
    #[test]
    fn data_member_lookup_distinguishes_roster_generation() {
        use crate::source_state::data::{DataDefinition, DataField, DataMember, DataVariant};
        let field_sym = SymbolHandle::from_parts(11, 1);
        let variant_sym = SymbolHandle::from_parts(12, 1);
        let mut program = TypedTrees::default();
        let members = program.tables.data_members.insert_many([
            DataMember::Field(DataField {
                symbol: field_sym,
                ..DataField::default()
            }),
            DataMember::Variant(DataVariant {
                symbol: variant_sym,
                ..DataVariant::default()
            }),
        ]);
        program.push_data_definition(DataDefinition {
            members,
            ..DataDefinition::default()
        });
        assert_eq!(
            program.data_field_positions_for_symbol(field_sym),
            vec![(0, 0, u32::MAX)]
        );
        assert_eq!(
            program.data_variant_position_for_symbol(variant_sym),
            Some((0, 1))
        );
        let roster = program.roots.data_definitions;
        program.roots.data_definitions = arena::HandleSpan::from_parts(
            arena::Handle::from_parts(
                roster.start().arena_index(),
                roster.start().generation() + 1,
            ),
            roster.count(),
        );
        assert!(
            program
                .data_field_positions_for_symbol(field_sym)
                .is_empty()
        );
        assert_eq!(program.data_variant_position_for_symbol(variant_sym), None);
    }

    #[test]
    fn lexical_machine_scope_retains_header_without_executable_root() {
        let symbol = SymbolHandle::from_parts(3, 1);
        let other_generation = SymbolHandle::from_parts(3, 2);
        let mut program = TypedTrees::default();
        let retained = program
            .tables
            .machines
            .insert(crate::source_state::machine::Machine {
                symbol,
                ..crate::source_state::machine::Machine::default()
            });
        assert!(program.machine_by_symbol(symbol).is_none());
        assert_eq!(
            program.machine_declaration_for_lexical_scope(symbol),
            Some(program.tables.machines.get(retained))
        );
        assert!(
            program
                .machine_declaration_for_lexical_scope(other_generation)
                .is_none()
        );
        assert!(
            program
                .machine_declaration_for_lexical_scope(SymbolHandle::invalid())
                .is_none()
        );

        let duplicate = program
            .tables
            .machines
            .insert(crate::source_state::machine::Machine {
                symbol,
                ..crate::source_state::machine::Machine::default()
            });
        assert_eq!(
            program.machine_declaration_for_lexical_scope(symbol),
            Some(program.tables.machines.get(retained))
        );
        program
            .tables
            .machines
            .get_mut(duplicate)
            .lifetime_parameters
            .push(crate::source_state::name::Identifier::from("conflicting"));
        assert!(
            program
                .machine_declaration_for_lexical_scope(symbol)
                .is_none()
        );
        assert!(program.tables.machines.free(duplicate));
        assert_eq!(
            program.machine_declaration_for_lexical_scope(symbol),
            Some(program.tables.machines.get(retained))
        );
        program.tables.machines.get_mut(retained).symbol = other_generation;
        assert!(
            program
                .machine_declaration_for_lexical_scope(symbol)
                .is_none()
        );
        assert_eq!(
            program.machine_declaration_for_lexical_scope(other_generation),
            Some(program.tables.machines.get(retained))
        );
    }

    #[test]
    fn lexical_machine_scope_distinguishes_span_relocation_from_conflicting_headers() {
        let owner = SymbolHandle::from_parts(7, 1);
        let unrelated = SymbolHandle::from_parts(8, 1);
        let next_root = SymbolHandle::from_parts(9, 1);
        let mut program = TypedTrees::default();
        program.push_machine(crate::source_state::machine::Machine {
            symbol: owner,
            lifetime_parameters: vec![crate::source_state::name::Identifier::from("declared")],
            ..crate::source_state::machine::Machine::default()
        });
        program
            .tables
            .machines
            .insert(crate::source_state::machine::Machine {
                symbol: unrelated,
                ..crate::source_state::machine::Machine::default()
            });
        program.push_machine(crate::source_state::machine::Machine {
            symbol: next_root,
            ..crate::source_state::machine::Machine::default()
        });
        assert_eq!(
            program
                .tables
                .machines
                .iter()
                .filter(|(_, machine)| machine.symbol == owner)
                .count(),
            2
        );
        program.roots.machines = arena::HandleSpan::empty();
        assert!(program.machine_by_symbol(owner).is_none());
        let header = program
            .machine_declaration_for_lexical_scope(owner)
            .unwrap();
        assert_eq!(header.lifetime_parameters[0].as_str(), "declared");
        let mut conflicting = header.clone();
        conflicting.lifetime_parameters.clear();
        program.tables.machines.insert(conflicting);
        assert!(
            program
                .machine_declaration_for_lexical_scope(owner)
                .is_none()
        );
    }

    #[test]
    fn lexical_machine_scope_prefers_current_header_and_tracks_projection() {
        let symbol = SymbolHandle::from_parts(5, 1);
        let mut program = TypedTrees::default();
        let retained = program
            .tables
            .machines
            .insert(crate::source_state::machine::Machine {
                symbol,
                name: crate::source_state::name::Identifier::from("retained"),
                ..crate::source_state::machine::Machine::default()
            });
        program.push_machine(crate::source_state::machine::Machine {
            symbol,
            name: crate::source_state::name::Identifier::from("current"),
            ..crate::source_state::machine::Machine::default()
        });
        assert_eq!(
            program.machine_declaration_for_lexical_scope(symbol),
            program.machine_by_symbol(symbol)
        );
        assert_eq!(
            program.machine_by_symbol(symbol).unwrap().name.as_str(),
            "current"
        );
        let mut projection = program.clone();
        projection.roots.machines = arena::HandleSpan::empty();
        assert!(projection.machine_by_symbol(symbol).is_none());
        assert!(
            projection
                .machine_declaration_for_lexical_scope(symbol)
                .is_none()
        );
        assert!(projection.tables.machines.free(retained));
        assert_eq!(
            projection
                .machine_declaration_for_lexical_scope(symbol)
                .unwrap()
                .name
                .as_str(),
            "current"
        );
        assert_eq!(
            program.machine_by_symbol(symbol).unwrap().name.as_str(),
            "current"
        );
    }

    #[test]
    fn parameter_occurrences_select_before_testing_binder_kind() {
        let symbol = SymbolHandle::from_parts(1, 1);
        let reference = TypeReferenceHandle::from_parts(1, 1);
        let mut program = TypedTrees::default();
        program
            .data_type_parameters
            .insert(parameter(symbol, TypeParameterKind::Type));
        program.data_type_parameters.insert(parameter(
            symbol,
            TypeParameterKind::Value {
                type_reference: reference,
            },
        ));

        let first = program.first_data_type_parameter_by_symbol(symbol).unwrap();
        assert_eq!(first.kind, TypeParameterKind::Type);
        assert!(!first.kind.is_const_or_value());
        assert_eq!(
            program.data_type_parameter_by_symbol(symbol).unwrap().kind,
            TypeParameterKind::Value {
                type_reference: reference,
            }
        );
    }

    #[test]
    fn parameter_occurrences_keep_complete_symbol_generations() {
        let original = SymbolHandle::from_parts(1, 1);
        let replacement = SymbolHandle::from_parts(1, 2);
        let mut program = TypedTrees::default();
        let first = program
            .data_type_parameters
            .insert(parameter(original, TypeParameterKind::Type));
        let other = program
            .data_type_parameters
            .insert(parameter(replacement, TypeParameterKind::Implementation));
        let last = program.data_type_parameters.insert(parameter(
            original,
            TypeParameterKind::Const {
                type_reference: TypeReferenceHandle::from_parts(2, 1),
            },
        ));

        assert_eq!(
            program.first_data_type_parameter_by_symbol(original),
            Some(program.data_type_parameters.get(first))
        );
        assert_eq!(
            program.data_type_parameter_by_symbol(original),
            Some(program.data_type_parameters.get(last))
        );
        assert_eq!(
            program.first_data_type_parameter_by_symbol(replacement),
            Some(program.data_type_parameters.get(other))
        );
        assert_eq!(
            program.data_type_parameter_by_symbol(replacement),
            Some(program.data_type_parameters.get(other))
        );
        for absent in [SymbolHandle::from_parts(1, 3), SymbolHandle::invalid()] {
            assert!(
                program
                    .first_data_type_parameter_by_symbol(absent)
                    .is_none()
            );
            assert!(program.data_type_parameter_by_symbol(absent).is_none());
        }
    }

    #[test]
    fn parameter_occurrences_refresh_mutation_reuse_and_cloned_owners() {
        let original = SymbolHandle::from_parts(1, 1);
        let replacement = SymbolHandle::from_parts(2, 1);
        let mut program = TypedTrees::default();
        assert!(
            program
                .first_data_type_parameter_by_symbol(original)
                .is_none()
        );
        assert!(program.data_type_parameter_by_symbol(original).is_none());
        let first = program
            .data_type_parameters
            .insert(parameter(original, TypeParameterKind::Type));
        assert_eq!(
            program.first_data_type_parameter_by_symbol(original),
            program.data_type_parameter_by_symbol(original)
        );
        let last = program.data_type_parameters.insert(parameter(
            original,
            TypeParameterKind::Value {
                type_reference: TypeReferenceHandle::from_parts(1, 1),
            },
        ));
        assert_eq!(
            program.data_type_parameter_by_symbol(original),
            Some(program.data_type_parameters.get(last))
        );
        program
            .data_type_parameters
            .mutate_handle(first, |parameter| parameter.symbol = replacement);
        assert_eq!(
            program.first_data_type_parameter_by_symbol(original),
            Some(program.data_type_parameters.get(last))
        );
        assert!(program.data_type_parameter_by_symbol(replacement).is_some());

        let mut snapshot = program.clone();
        snapshot
            .data_type_parameters
            .mutate_handle(first, |parameter| {
                parameter.kind = TypeParameterKind::Implementation;
            });
        assert_eq!(
            snapshot
                .first_data_type_parameter_by_symbol(replacement)
                .unwrap()
                .kind,
            TypeParameterKind::Implementation
        );
        assert_eq!(
            program
                .first_data_type_parameter_by_symbol(replacement)
                .unwrap()
                .kind,
            TypeParameterKind::Type
        );

        assert!(program.data_type_parameters.free(first));
        assert!(
            program
                .first_data_type_parameter_by_symbol(replacement)
                .is_none()
        );
        let reused = program.data_type_parameters.insert(parameter(
            original,
            TypeParameterKind::Const {
                type_reference: TypeReferenceHandle::from_parts(2, 1),
            },
        ));
        assert_eq!(first.arena_index(), reused.arena_index());
        assert_ne!(first.generation(), reused.generation());
        assert_eq!(
            program.first_data_type_parameter_by_symbol(original),
            Some(program.data_type_parameters.get(reused))
        );
        assert_eq!(
            program.data_type_parameter_by_symbol(original),
            Some(program.data_type_parameters.get(last))
        );
        assert!(
            snapshot
                .first_data_type_parameter_by_symbol(replacement)
                .is_some()
        );
    }

    #[test]
    fn named_value_types_refresh_after_parameter_storage_replacement() {
        let symbol = SymbolHandle::from_parts(7, 3);
        let first_type = TypeReferenceHandle::from_parts(1, 1);
        let replacement_type = TypeReferenceHandle::from_parts(2, 1);
        let parameter = |type_reference| crate::source_state::signature::StateParameter {
            symbol,
            type_reference,
            ..crate::source_state::signature::StateParameter::default()
        };
        let first_parameter_type = |trees: &TypedTrees| {
            trees
                .tables
                .state_parameters
                .handles_for_symbol(symbol)
                .first()
                .map(|handle| trees.tables.state_parameters.get(*handle).type_reference)
        };
        let mut program = TypedTrees::default();
        let original_handle = program.state_parameters.insert(parameter(first_type));
        assert_eq!(first_parameter_type(&program), Some(first_type));
        let snapshot = program.clone();

        let mut replacement = arena::Arena::default();
        let replacement_handle = replacement.insert(parameter(replacement_type));
        assert_eq!(original_handle, replacement_handle);
        assert_ne!(program.state_parameters.revision(), replacement.revision());

        program.state_parameters = replacement.into();
        assert_eq!(first_parameter_type(&program), Some(replacement_type));
        assert_eq!(first_parameter_type(&snapshot), Some(first_type));

        let frozen_replacement = crate::source_state::FrozenTypedTrees::from(program);
        let frozen_snapshot = crate::source_state::FrozenTypedTrees::from(snapshot);
        assert_eq!(
            first_parameter_type(&frozen_replacement),
            Some(replacement_type)
        );
        assert_eq!(first_parameter_type(&frozen_snapshot), Some(first_type));
    }

    #[test]
    fn machine_scope_lookup_follows_storage_replacement_and_independent_clones() {
        use crate::source_state::machine::Machine;
        let root = SymbolHandle::from_parts(10, 1);
        let retained = SymbolHandle::from_parts(11, 1);
        let next_root = SymbolHandle::from_parts(12, 1);
        let next_retained = SymbolHandle::from_parts(13, 1);
        let mut program = TypedTrees::default();
        program.push_machine(Machine {
            symbol: root,
            ..Default::default()
        });
        let retained_handle = program.tables.machines.insert(Machine {
            symbol: retained,
            name: "original".into(),
            ..Default::default()
        });
        assert_eq!(program.machine_by_symbol(root).unwrap().symbol, root);
        assert_eq!(
            program
                .machine_declaration_for_lexical_scope(retained)
                .unwrap()
                .name
                .as_str(),
            "original"
        );
        let mut fork = program.clone();
        fork.tables.machines.get_mut(retained_handle).name = "fork".into();
        assert_eq!(
            fork.machine_declaration_for_lexical_scope(retained)
                .unwrap()
                .name
                .as_str(),
            "fork"
        );
        assert_eq!(
            program
                .machine_declaration_for_lexical_scope(retained)
                .unwrap()
                .name
                .as_str(),
            "original"
        );
        let revision = program.tables.machines.revision();
        let mut replacement = arena::Arena::new();
        replacement.insert(Machine {
            symbol: next_root,
            ..Default::default()
        });
        replacement.insert(Machine {
            symbol: next_retained,
            ..Default::default()
        });
        assert_ne!(replacement.revision(), revision);
        program.tables.machines = replacement.into();
        assert!(program.machine_by_symbol(root).is_none());
        assert_eq!(
            program.machine_by_symbol(next_root).unwrap().symbol,
            next_root
        );
        assert!(
            program
                .machine_declaration_for_lexical_scope(retained)
                .is_none()
        );
        assert_eq!(
            program
                .machine_declaration_for_lexical_scope(next_retained)
                .unwrap()
                .symbol,
            next_retained
        );
        assert!(
            program
                .machine_declaration_for_lexical_scope(SymbolHandle::from_parts(13, 2))
                .is_none()
        );
    }
}
