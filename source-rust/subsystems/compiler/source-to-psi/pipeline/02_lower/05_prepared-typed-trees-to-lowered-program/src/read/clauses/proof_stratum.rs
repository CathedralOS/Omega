/*
Which declarations are mathematical only. Data that contains itself by value
has no layout, so no value of it is stored and no machine over it runs: such a
machine is a definition or a law, read into the compilation's mathematical
signature (`crate::mathematics`) and never lowered to operations.
Data with a field of such a type has no layout either, so it is mathematical
too, however many declarations lie between. A static machine parameter
indexes a proof family on declared fields and cases, or selects an executable
worker on an opaque provider type. An erased field is not one of
those: it has no layout of its own, so it gives its record none either.

The test reads the declaration as written. A field or payload field that
names its own declaration, or a mathematical one, makes the data proof-only;
a machine with a formal or a result of such a type is a proof machine, and so
is a machine declared inside one. A machine that takes and returns nothing is
one when an `ensures` states an `Identity` over such a type: it is a law with
no formals, such as `length(Seq::Empty)` being `Zero`.
*/

use crate::source_state::data::{DataDefinition, DataField, DataMember};
use crate::source_state::machine::Machine;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;

use crate::read::Program;

/// What a field of a generic declaration's case holds, read from the
/// template as written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TemplateField {
    /// The declaration itself at its own parameters, in order.
    Recursive,
    /// The type parameter at this position.
    Parameter(u32),
    /// A type that names no parameter: the same at every application.
    Closed,
}

impl Program<'_> {
    fn names_data(&self, reference: TypeReferenceHandle) -> Option<SymbolHandle> {
        if !reference.is_valid() {
            return None;
        }
        match self.typed.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. }
                if symbol.is_valid()
                    && self.typed.symbols.builtin_type_atom(*symbol).is_none()
                    && self.data_declaration(*symbol).is_some() =>
            {
                Some(*symbol)
            }
            // A declaration applied at arguments (`Vector<previous,
            // previous_total>`) names that declaration.
            TypeReferenceNode::Generic { base_symbol, .. }
                if base_symbol.is_valid() && self.data_declaration(*base_symbol).is_some() =>
            {
                Some(*base_symbol)
            }
            _ => None,
        }
    }

    /// Whether a field of this declaration, or of one of its cases, has the
    /// declaration itself as its type.
    pub(crate) fn contains_itself_directly(&self, data: &DataDefinition) -> bool {
        self.any_field_declaration(data, &mut |symbol| symbol == data.symbol)
    }

    /// Whether the declaration contains itself: a field of it, or of one of
    /// its cases, has the declaration as its type, directly or through the
    /// fields of other declarations. The declarations it so reaches and that
    /// reach it again are one mutual block with it (`signature::record_block`).
    pub(crate) fn contains_itself(&self, data: &DataDefinition) -> bool {
        // Instantiated fields can mention the same constructor at a smaller
        // type argument, as in Option<Option<A>>. Recursion is a property of
        // the declared field types.
        let declaration = self
            .typed
            .unique_data_definition_by_symbol(data.symbol)
            .unwrap_or(data);
        self.reaches(declaration, declaration.symbol, &mut Vec::new())
    }

    /// Visit each declaration a field of `data`, or of one of its cases, names,
    /// stopping at the first declaration accepted by `visit`.
    fn any_field_declaration(
        &self,
        data: &DataDefinition,
        visit: &mut dyn FnMut(SymbolHandle) -> bool,
    ) -> bool {
        let typed = self.typed;
        for member in typed.data_members(data) {
            match member {
                DataMember::Field(field) => {
                    if self.any_names_through(field.type_reference, visit) {
                        return true;
                    }
                }
                DataMember::Variant(variant) => {
                    for field in typed.data_payload_fields(variant) {
                        if self.any_names_through(field.type_reference, visit) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// Visit the declarations a field's type names: the data it names, or, for a
    /// callable (`data Branch = machine(index: u64) -> Tree ..`), every
    /// declaration its parameters and its result name. A field holding a
    /// callable whose result is the data holds a child for each argument;
    /// one whose parameter names the data is a negative occurrence, which
    /// the signature refuses at the declaration.
    fn any_names_through(
        &self,
        reference: TypeReferenceHandle,
        visit: &mut dyn FnMut(SymbolHandle) -> bool,
    ) -> bool {
        if let Some(symbol) = self.names_data(reference) {
            if visit(symbol) {
                return true;
            }
            // An application names its type arguments too: `Rose`, holding
            // a `Seq<Rose>`, reaches itself through `Seq` (a nested
            // inductive).
            let table = &self.typed.type_reference_table;
            if let TypeReferenceNode::Generic { arguments, .. } = table.type_reference(reference) {
                for &argument in table.type_reference_handles(*arguments) {
                    if self.any_names_through(argument, visit) {
                        return true;
                    }
                }
            }
            return false;
        }
        if !reference.is_valid() {
            return false;
        }
        let typed = self.typed;
        let TypeReferenceNode::Callable { contract } =
            typed.type_reference_table.type_reference(reference)
        else {
            return false;
        };
        if !typed.runtime_callable_contracts.is_valid(*contract) {
            return false;
        }
        let signature = &typed.runtime_callable_contract(*contract).signature;
        for parameter in typed
            .state_parameters
            .span(signature.parameters)
            .unwrap_or_default()
        {
            if self.any_names_through(parameter.type_reference, visit) {
                return true;
            }
        }
        self.any_names_through(signature.return_type, visit)
    }

    fn reaches(
        &self,
        data: &DataDefinition,
        target: SymbolHandle,
        visited: &mut Vec<SymbolHandle>,
    ) -> bool {
        self.any_field_declaration(data, &mut |symbol| {
            if symbol == target {
                return true;
            }
            if visited.contains(&symbol) {
                return false;
            }
            visited.push(symbol);
            self.typed
                .unique_data_definition_by_symbol(symbol)
                .is_some_and(|next| self.reaches(next, target, visited))
        })
    }

    /// Whether a type is a callable whose parameters or result name data
    /// that is mathematical: a stored function of such data, which is no
    /// more stored than the data is.
    pub(crate) fn is_mathematical_callable(&self, reference: TypeReferenceHandle) -> bool {
        if !reference.is_valid()
            || !matches!(
                self.typed.type_reference_table.type_reference(reference),
                TypeReferenceNode::Callable { .. }
            )
        {
            return false;
        }
        self.any_names_through(reference, &mut |symbol| {
            self.typed
                .unique_data_definition_by_symbol(symbol)
                .is_some_and(|data| self.is_mathematical_data(data))
        })
    }

    /// Whether the declaration of `data` takes a static machine parameter,
    /// as the proof family `Sequence<S, const At: Sampler<S>>` and the
    /// opaque execution owner `ReadyActivation` both do.
    pub(in crate::read) fn has_machine_binder(&self, data: &DataDefinition) -> bool {
        let template = data
            .generic_instance
            .and_then(
                |origin| match self.typed.type_reference_table.type_reference(origin) {
                    TypeReferenceNode::Generic { base_symbol, .. } => Some(*base_symbol),
                    _ => None,
                },
            )
            .unwrap_or(data.symbol);
        self.typed
            .unique_data_definition_by_symbol(template)
            .is_some_and(|template| {
                self.typed
                    .data_type_parameters(template)
                    .iter()
                    .any(|parameter| {
                        matches!(
                            parameter.kind,
                            crate::source_state::data::TypeParameterKind::Machine { .. }
                        )
                    })
            })
    }

    /// Whether the data contains itself, or has a field or payload field of
    /// data that is mathematical.
    pub(crate) fn is_mathematical_data(&self, data: &DataDefinition) -> bool {
        self.mathematical_within(data, &mut Vec::new())
    }

    fn mathematical_within(&self, data: &DataDefinition, visiting: &mut Vec<SymbolHandle>) -> bool {
        // An opaque provider can index its executable owner by the selected machine.
        // Only a checked shape uses a machine binder as evidence of proof-only data.
        if self.contains_itself(data)
            || (data.supply_mode == language_core::DataSupplyMode::CheckedShape
                && self.has_machine_binder(data))
        {
            return true;
        }
        // A quotient has the layout of what it is a quotient of: none, when
        // that is mathematical data.
        if let Some(quotient) = &data.quotient {
            return self
                .names_data(quotient.carrier)
                .and_then(|symbol| self.typed.unique_data_definition_by_symbol(symbol))
                .is_some_and(|carrier| {
                    !visiting.contains(&carrier.symbol)
                        && self.mathematical_within(carrier, visiting)
                });
        }
        let typed = self.typed;
        let members = typed.data_members(data);
        if members.is_empty() {
            return false;
        }
        // A declaration reached again through other declarations is being
        // decided further up; it adds nothing here.
        if visiting.contains(&data.symbol) {
            return false;
        }
        visiting.push(data.symbol);
        // An erased field has no layout, so mathematical data held in one
        // takes none from its record: the record is stored without it
        // (contracts.md: "Erased fields need not enter the executable
        // structural-type graph").
        let mathematical = |field: &DataField, visiting: &mut Vec<SymbolHandle>| {
            field.relevance != language_core::BindingRelevance::Erased
                && (crate::read::mathematics::universe(typed, field.type_reference).is_some()
                    || self
                        .names_data(field.type_reference)
                        .and_then(|symbol| typed.unique_data_definition_by_symbol(symbol))
                        .is_some_and(|field| self.mathematical_within(field, visiting)))
        };
        let found = members.iter().any(|member| match member {
            DataMember::Field(field) => mathematical(field, visiting),
            DataMember::Variant(variant) => typed
                .data_payload_fields(variant)
                .iter()
                .any(|field| mathematical(field, visiting)),
        });
        visiting.pop();
        found
    }

    pub(in crate::read) fn proof_only_type(&self, reference: TypeReferenceHandle) -> bool {
        self.names_data(reference)
            .and_then(|symbol| self.typed.unique_data_definition_by_symbol(symbol))
            .is_some_and(|data| self.is_mathematical_data(data))
    }

    /// The fields of each case of the generic declaration `symbol`, read from
    /// its template: how many type parameters it has, and for each payload
    /// field whether it holds the declaration itself, a parameter or a type
    /// that names no parameter. A field whose type applies a parameter
    /// inside another type (`Option<T>`), or names the declaration at other
    /// arguments than its own parameters, is refused here: the kernel's
    /// declaration of the block has no form for it yet.
    pub(crate) fn generic_template_fields(
        &self,
        symbol: SymbolHandle,
    ) -> Result<(u32, Vec<Vec<TemplateField>>), &'static str> {
        let typed = self.typed;
        let template = typed
            .unique_data_definition_by_symbol(symbol)
            .ok_or("generic mathematical data lost its template")?;
        let parameters = typed.data_type_parameters(template);
        let count = u32::try_from(parameters.len())
            .map_err(|_| "generic mathematical data with too many parameters")?;
        let parameter = |reference: TypeReferenceHandle| match typed
            .type_reference_table
            .type_reference(reference)
        {
            TypeReferenceNode::Named { symbol, .. } => {
                parameters.iter().position(|known| known.symbol == *symbol)
            }
            _ => None,
        };
        let members = typed.data_members(template);
        let mut cases = Vec::with_capacity(members.len());
        for member in members.iter() {
            let DataMember::Variant(variant) = member else {
                return Err("generic data that contains itself outside a case");
            };
            let payload_fields = typed.data_payload_fields(variant);
            let mut fields = Vec::with_capacity(payload_fields.len());
            for field in payload_fields.iter() {
                if is_erased_field(field) {
                    return Err("generic data that contains itself with an erased field");
                }
                let reference = field.type_reference;
                let read = if let Some(position) = parameter(reference) {
                    TemplateField::Parameter(position as u32)
                } else if self.names_data(reference) == Some(template.symbol) {
                    let TypeReferenceNode::Generic { arguments, .. } =
                        typed.type_reference_table.type_reference(reference)
                    else {
                        return Err("generic data that contains itself without its parameters");
                    };
                    let arguments = typed
                        .type_reference_table
                        .type_reference_handles(*arguments);
                    let own = arguments.len() == parameters.len()
                        && arguments
                            .iter()
                            .enumerate()
                            .all(|(position, &argument)| parameter(argument) == Some(position));
                    if !own {
                        return Err(
                            "generic data that contains itself at other arguments than its own parameters",
                        );
                    }
                    TemplateField::Recursive
                } else if !parameters.is_empty() && self.names_parameter(reference, parameters) {
                    return Err("generic data with a field whose type applies a parameter");
                } else {
                    TemplateField::Closed
                };
                fields.push(read);
            }
            cases.push(fields);
        }
        Ok((count, cases))
    }

    /// Whether the type names any of `parameters`, at any depth.
    fn names_parameter(
        &self,
        reference: TypeReferenceHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    ) -> bool {
        let table = &self.typed.type_reference_table;
        match table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } => {
                parameters.iter().any(|known| known.symbol == *symbol)
            }
            TypeReferenceNode::Generic { arguments, .. } => table
                .type_reference_handles(*arguments)
                .iter()
                .any(|&argument| self.names_parameter(argument, parameters)),
            TypeReferenceNode::Reference { referee, .. } => {
                self.names_parameter(*referee, parameters)
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.names_parameter(*base_type, parameters)
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                self.names_parameter(*element_type, parameters)
            }
            // Any other form is read as naming one: the field is refused
            // rather than declared at a type it may depend on.
            _ => true,
        }
    }

    /// Whether every parameter of the declaration `data` applies is a type
    /// parameter: no `const`, value or machine parameter.
    pub(crate) fn type_arguments_only(&self, data: &DataDefinition) -> bool {
        let typed = self.typed;
        typed
            .unique_data_definition_by_symbol(data.symbol)
            .is_some_and(|template| {
                typed
                    .data_type_parameters(template)
                    .iter()
                    .all(|parameter| {
                        matches!(
                            parameter.kind,
                            crate::source_state::data::TypeParameterKind::Type
                        )
                    })
            })
    }

    /// Whether an `ensures` of the machine is an `Identity` whose type
    /// argument is proof-only data.
    fn states_identity_of_proof_data(&self, machine: &Machine) -> bool {
        let typed = self.typed;
        let Some(contracts) = typed.signature_contracts.span(machine.contracts) else {
            return false;
        };
        contracts.iter().any(|contract| {
            matches!(
                contract.kind,
                crate::source_state::signature::SignatureContractKind::Ensures
            ) && typed
                .proof_facts
                .span(contract.facts)
                .is_some_and(|facts| facts.iter().any(|fact| self.proof_identity(fact)))
        })
    }

    fn proof_identity(&self, fact: &crate::source_state::domain::ProofFact) -> bool {
        let typed = self.typed;
        let Some(&expression) = fact.as_expression() else {
            return false;
        };
        let crate::source_state::expression::ExpressionNode::Call(call) =
            typed.expression_table.expression(expression)
        else {
            return false;
        };
        typed
            .symbols
            .fixed_core_declaration_for_symbol(call.target_symbol)
            == Some(symbols::FixedCoreDeclaration::Identity)
            && call
                .machine_arguments
                .first()
                .is_some_and(|argument| self.proof_only_type(argument.type_reference))
    }

    /// A direct theorem citation has ordinary inputs and no running result.
    /// Its premises are checked at calls. The mathematical signature checks
    /// the entire declaration, including the theorem application and conclusion.
    pub(in crate::read) fn direct_proof_citation(&self, machine: &Machine) -> bool {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::signature::SignatureContractKind;
        use crate::source_state::statement::StatementNode;
        let typed = self.typed;
        if !machine.body_is_present
            || !machine.supplies_checked_body()
            || machine.has_specialization_parameters()
            || machine.has_data_owner()
            || machine.suspends
            || machine.blocks
            || !machine.owned_data.is_empty()
            || !machine.lifetime_parameters.is_empty()
            || !machine.declared_type_equations.is_empty()
            || !machine.satisfies.is_empty()
            || !machine.invokes.is_empty()
            || machine.purpose.is_active_case_visitor()
            || !matches!(typed.machine_instantiation(machine.symbol), Ok(None))
            || self.enclosing_machine(machine.symbol).is_some()
        {
            return false;
        }
        let states = typed.machine_states(machine);
        let Some(state) = states.first() else {
            return false;
        };
        if states.len() != 1
            || state.return_type.is_valid()
            || state.parameters.is_empty()
            || !typed
                .state_parameters
                .span(state.parameters)
                .is_some_and(|formals| {
                    formals.iter().all(|formal| {
                        formal.relevance != language_core::BindingRelevance::Erased
                            && !self.proof_only_type(formal.type_reference)
                    })
                })
        {
            return false;
        }
        let Some(contracts) = typed.signature_contracts.span(machine.contracts) else {
            return false;
        };
        let mut clauses = contracts.iter();
        let (Some(premises), Some(conclusions), None) =
            (clauses.next(), clauses.next(), clauses.next())
        else {
            return false;
        };
        if premises.kind != SignatureContractKind::Requires
            || premises.facts.is_empty()
            || conclusions.kind != SignatureContractKind::Ensures
            || conclusions.facts.is_empty()
            || !typed
                .proof_facts
                .span(conclusions.facts)
                .is_some_and(|facts| facts.iter().all(|fact| self.proof_identity(fact)))
        {
            return false;
        }
        let [StatementNode::Call(call)] = typed.statement_table.statements(state.statement_nodes)
        else {
            return false;
        };
        if call.runtime_call.is_some()
            || call.static_requirement_dispatch.is_some()
            || call.static_machine_parameter.is_valid()
            || call.discards_result
            || call.installed_interrupt_operation.is_some()
            || call
                .operational_acknowledgement
                .has_waiting_acknowledgement()
            || !call.evidence_arguments.is_empty()
            || !call.machine_arguments.is_empty()
            || call.receiver_root_symbol.is_valid()
            || call.receiver_symbol.is_valid()
            || !call.receiver.is_empty()
        {
            return false;
        }
        // Statement arguments and expression arguments have separate arenas.
        // Permit names and nullary cases only, never a nested computation.
        let arguments = typed.statement_table.expression_handles(call.arguments);
        if arguments.is_empty()
            || !arguments.iter().all(|argument| {
                match typed.expression_table.expression(*argument) {
                    ExpressionNode::Name(path) => !path.static_application.is_valid(),
                    ExpressionNode::StructLiteral(case) => {
                        case.package.is_none()
                            && case.case_symbol.is_some()
                            && case.fields.is_empty()
                            && !case.zero_omitted_fields
                            && self.proof_only_type(case.application_type)
                    }
                    _ => false,
                }
            })
        {
            return false;
        }
        // Conformance rows may be checked only at specialization. The
        // citation must always be a root of the local signature.
        if typed.conformances().iter().any(|conformance| {
            conformance
                .rows
                .iter()
                .any(|row| row.realization_machine == machine.symbol)
        }) {
            return false;
        }
        // A relevant proof-only parameter rules out an executable target.
        typed
            .machine_by_own_or_state_symbol(call.target_symbol)
            .and_then(|target| typed.machine_states(target).first())
            .is_some_and(|entry| {
                !entry.return_type.is_valid()
                    && typed
                        .state_parameters
                        .span_or_empty(entry.parameters)
                        .iter()
                        .any(|formal| {
                            formal.relevance != language_core::BindingRelevance::Erased
                                && self.proof_only_type(formal.type_reference)
                        })
            })
    }

    /// A law observing an inductive value or a value of a bound type needs
    /// the same kernel terms for its inputs, definition and erased proof.
    pub(crate) fn kernel_term_proposition(
        &self,
        definition: &crate::source_state::mathematical::MathematicalDefinition,
    ) -> bool {
        use crate::source_state::mathematical::{MathematicalBody, MathematicalType};
        if !self.typed.mathematical_types.is_valid(definition.result) {
            return false;
        }
        let MathematicalType::Ordinary(reference) = self.typed.mathematical_type(definition.result)
        else {
            return false;
        };
        // Recursive mathematical data has no executable record layout. All
        // formulas over it, including strict squashes, are checked in the
        // kernel signature that owns its inductive type.
        if matches!(definition.body, MathematicalBody::Definition(_))
            && self.typed.mathematical_sort_argument(*reference).is_some()
            && self
                .typed
                .mathematical_parameters(definition.parameters)
                .iter()
                .any(|input| {
                    matches!(self.typed.mathematical_type(input.ty),
                    MathematicalType::Ordinary(reference) if self.proof_only_type(*reference))
                })
        {
            return true;
        }
        self.typed
            .mathematical_sort_argument(*reference)
            .is_some_and(|(sort, _)| sort == symbols::FixedCoreDeclaration::Type)
            && match definition.body {
                MathematicalBody::DependentArrow { binders, .. } => self
                    .typed
                    .mathematical_parameters(binders)
                    .iter()
                    .any(|parameter| {
                        matches!(
                            self.typed.mathematical_type(parameter.ty),
                            MathematicalType::Arrow { .. }
                        )
                    }),
                MathematicalBody::Definition(body) => {
                    use crate::source_state::expression::ExpressionNode;
                    let ExpressionNode::Call(call) = self.typed.expression_table.expression(body)
                    else {
                        return false;
                    };
                    let [carrier] = call.machine_arguments.as_ref() else {
                        return false;
                    };
                    if self
                        .typed
                        .symbols
                        .fixed_core_declaration_for_symbol(call.target_symbol)
                        != Some(symbols::FixedCoreDeclaration::Identity)
                    {
                        return false;
                    }
                    // A finite family such as Option<T> still depends on an
                    // arbitrary carrier. Its identity is checked under T's
                    // kernel binder, even though the family is not recursive.
                    if self.proof_only_type(carrier.type_reference) {
                        return true;
                    }
                    let binder_params = self
                        .typed
                        .data_type_parameters
                        .span_or_empty(definition.binders);
                    let binders = if binder_params.is_empty() {
                        Vec::new()
                    } else {
                        binder_params
                            .iter()
                            .map(|binder| binder.symbol)
                            .collect::<Vec<_>>()
                    };
                    if !binders.is_empty()
                        && self
                            .typed
                            .type_reference_mentions_any(carrier.type_reference, &binders)
                    {
                        return true;
                    }
                    self.typed
                        .mathematical_parameters(definition.parameters)
                        .iter()
                        .any(|input| {
                            let MathematicalType::Ordinary(reference) =
                                self.typed.mathematical_type(input.ty)
                            else {
                                return false;
                            };
                            self.proof_only_type(*reference)
                                || (!binders.is_empty()
                                    && self.typed.type_reference_mentions_any(*reference, &binders))
                        })
                }
                MathematicalBody::Assumption => false,
            }
    }

    pub(in crate::read) fn mathematical_binder(
        &self,
        parameter: &crate::source_state::data::TypeParameter,
    ) -> bool {
        match parameter.kind {
            crate::source_state::data::TypeParameterKind::Type => true,
            crate::source_state::data::TypeParameterKind::Value { type_reference } => {
                crate::read::mathematics::is_level_type_reference(self.typed, type_reference)
                    || self
                        .typed
                        .mathematical_sort_argument(type_reference)
                        .is_some()
            }
            _ => false,
        }
    }

    /// A nested step of a finite theorem inherits its mathematical type
    /// binders even when the step states no clause of its own.
    pub(in crate::read) fn in_named_law(&self, machine: &Machine) -> bool {
        self.named_law_clause(machine).is_some()
            || self
                .enclosing_machine(machine.symbol)
                .and_then(|enclosing| self.typed.machine_by_symbol(enclosing))
                .is_some_and(|outer| self.in_named_law(outer))
    }

    pub(crate) fn named_law_clause(
        &self,
        machine: &Machine,
    ) -> Option<crate::source_state::expression::ExpressionHandle> {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::signature::SignatureContractKind;
        let typed = self.typed;
        let state = typed.machine_states(machine).first()?;
        if state.return_type.is_valid()
            || typed
                .state_parameters
                .span_or_empty(state.parameters)
                .iter()
                .any(|formal| formal.relevance != language_core::BindingRelevance::Erased)
        {
            return None;
        }
        let contracts = typed.signature_contracts.span(machine.contracts)?;
        if contracts.len() != 1 {
            return None;
        }
        let contract = contracts.iter().next()?;
        if contract.kind != SignatureContractKind::Ensures {
            return None;
        }
        let facts = typed.proof_facts.span(contract.facts)?;
        if facts.len() != 1 {
            return None;
        }
        let fact = facts.iter().next()?;
        let expression = *fact.as_expression()?;
        let ExpressionNode::Call(call) = typed.expression_table.expression(expression) else {
            return None;
        };
        let (_, definition) = self.mathematical_definition(call.target_symbol)?;
        self.kernel_term_proposition(definition)
            .then_some(expression)
    }

    /// The trait a machine satisfies a requirement of, with the data each of
    /// the trait's type arguments names and the name after `as`, if any:
    /// which conformance the machine is a part of. Read from the declaration
    /// as written, before the machine.
    pub(crate) fn conformance(
        &self,
        machine: &Machine,
    ) -> Option<(SymbolHandle, Vec<Option<SymbolHandle>>, Option<String>)> {
        let typed = self.typed;
        let mut edges = typed.machine_trait_conformances(machine).into_iter();
        let (Some(edge), None) = (edges.next(), edges.next()) else {
            return None;
        };
        let Some(crate::source_state::machine::SatisfiedDeclaration::Trait { definition, .. }) =
            crate::source_state::machine::resolve_satisfied_declaration(typed, machine, edge)
        else {
            return None;
        };
        let application =
            crate::source_state::trait_definition::AppliedTraitScope::from_machine_conformance(
                typed, machine, edge,
            )?;
        Some((
            definition.symbol,
            application
                .substitutions
                .iter()
                .map(|(_, argument)| self.names_data(*argument))
                .collect(),
            edge.alias.as_ref().map(|alias| alias.as_str().to_owned()),
        ))
    }

    /// The machine a nested machine is declared inside, if any.
    pub(crate) fn enclosing_machine(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        let typed = self.typed;
        let mut enclosing = typed.symbols.get(symbol).parent;
        while enclosing.is_valid() && typed.symbols.symbols().nodes().is_valid(enclosing) {
            if let Some(outer) = typed.machine_by_symbol(enclosing) {
                return (outer.symbol != symbol).then_some(outer.symbol);
            }
            enclosing = typed.symbols.get(enclosing).parent;
        }
        None
    }

    /// Whether the machine is a definition or a law over data that contains
    /// itself, or is declared inside one: it returns such data, takes it in
    /// a formal that is not erased, or returns nothing and takes nothing
    /// but erased values, one of them such data. A machine that runs and
    /// only holds such data in erased formals is not one: the value is
    /// evidence it carries for the checker.
    pub(crate) fn proof_machine(&self, machine: &Machine) -> bool {
        let typed = self.typed;
        let own = typed.machine_states(machine).first().is_some_and(|entry| {
            let formals = typed.state_parameters.span(entry.parameters);
            let erased = |formal: &crate::source_state::signature::StateParameter| {
                formal.relevance == language_core::BindingRelevance::Erased
            };
            self.proof_only_type(entry.return_type)
                || self.named_law_clause(machine).is_some()
                || (!entry.return_type.is_valid() && self.direct_proof_citation(machine))
                || formals.as_ref().is_some_and(|formals| {
                    formals.iter().any(|formal| {
                        !erased(formal) && self.proof_only_type(formal.type_reference)
                    })
                })
                || (!entry.return_type.is_valid()
                    && formals.as_ref().is_some_and(|formals| {
                        formals.iter().all(erased)
                            && formals
                                .iter()
                                .any(|formal| self.proof_only_type(formal.type_reference))
                    }))
                || (!entry.return_type.is_valid()
                    && formals.as_ref().is_none_or(|formals| formals.is_empty())
                    && self.states_identity_of_proof_data(machine))
        });
        if own {
            return true;
        }
        self.enclosing_machine(machine.symbol)
            .and_then(|enclosing| typed.machine_by_symbol(enclosing))
            .is_some_and(|outer| self.proof_machine(outer))
    }
}

fn is_erased_field(field: &DataField) -> bool {
    field.relevance == language_core::BindingRelevance::Erased
}
