/*
Integer carrier families: which kind of computational integer a type is, and
what a generic body may assume about a type parameter's kind.

`numeric_values.md`, "Integer carrier families": `is_integer::<T>()`,
`is_signed_integer::<T>()`, `is_unsigned_integer::<T>()` and
`is_fixed_width_integer::<T>()` are ordinary checked machines in
`core::integer`. Each states its answer in its `ensures` from one metadata
query, `integer::carrier::<T>()`, whose fields this module answers from the
type's carrier identity: the sign and width of the one integer identity
(`IntegerType`, `FixedInteger`), an integer family head written alone (the
unbounded `i` and `u`), and nothing else. Every other type, nominal data with
an integer representation included, is no integer. Nothing here knows the
four query names: a call contributes a carrier fact only through its checked
`ensures result == ...` (`Program::type_truth`).

A generic check form leaves its type parameters rigid. Its own `requires`
clauses that classify a rigid parameter are its premises (`assume_premises`):
generics.md, "Integer carrier constraints", "A checked classification fact
refines the operations available for that carrier". A callee's requirement
over that parameter is then decided from those premises alone; one they do
not decide is an obligation the generic body does not establish.
*/

use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableCallExpression};
use crate::source_state::static_applications::StaticMachineBindingValue;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::{IntegerCarrier, IntegerSign, MachineId, ScalarType};
use symbols::{BuiltinTypeAtom, SymbolHandle, SymbolKind};
use terminal_check_tables::Checked;
use terminal_check_tables::values::RigidType;

use crate::body::ValueType;
use crate::read::Program;

/// Field of `integer::Carrier`, matched by its toolchain declaration name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum Facet {
    Integer,
    Signed,
    FixedWidth,
    Qualified,
}

impl Facet {
    fn of_field(name: &str) -> Option<Self> {
        match name {
            "integer" => Some(Self::Integer),
            "signed" => Some(Self::Signed),
            "fixed_width" => Some(Self::FixedWidth),
            "qualified" => Some(Self::Qualified),
            _ => None,
        }
    }
}

/// Endpoint field of `integer::Bounds<T>`, matched by its toolchain name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum BoundsEndpoint {
    Minimum,
    Maximum,
}

impl BoundsEndpoint {
    fn of_field(name: &str) -> Option<Self> {
        match name {
            "minimum" => Some(Self::Minimum),
            "maximum" => Some(Self::Maximum),
            _ => None,
        }
    }
}

/// Resolved value of a `carrier::<T>().width_bits`, `bounds::<T>().minimum`/`.maximum`,
/// or statically satisfied open-width query call.
#[derive(Debug, Clone, Copy)]
pub(in crate::read) enum CarrierQuery {
    WidthBits(u64),
    WidthParam(semantic_vocabulary::WidthParameter),
    Bounds {
        integer: semantic_vocabulary::IntegerType,
        endpoint: BoundsEndpoint,
    },
}

/// Known integer-family properties for a type. Closed types know every facet;
/// rigid type parameters know only what premises state (`None` otherwise).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct CarrierFacts {
    integer: Option<bool>,
    signed: Option<bool>,
    fixed_width: Option<bool>,
    qualified: Option<bool>,
}

impl CarrierFacts {
    /// Facts for any type that is not a computational integer.
    const NOT_INTEGER: Self = Self {
        integer: Some(false),
        signed: Some(false),
        fixed_width: Some(false),
        qualified: None,
    };

    fn integer(sign: IntegerSign, fixed_width: bool, qualified: Option<bool>) -> Self {
        Self {
            integer: Some(true),
            signed: Some(sign == IntegerSign::Signed),
            fixed_width: Some(fixed_width),
            qualified,
        }
    }

    pub(in crate::read) fn assume_unqualified(&mut self) {
        self.qualified = Some(false);
    }

    /// Returns `facet` including direct implications: signed or fixed-width
    /// implies integer, and non-integer implies neither.
    pub(in crate::read) fn facet(self, facet: Facet) -> Option<bool> {
        match facet {
            Facet::Integer => self
                .integer
                .or((self.signed == Some(true) || self.fixed_width == Some(true)).then_some(true)),
            Facet::Signed if self.integer == Some(false) => Some(false),
            Facet::FixedWidth if self.integer == Some(false) => Some(false),
            Facet::Signed => self.signed,
            Facet::FixedWidth => self.fixed_width,
            Facet::Qualified => self.qualified,
        }
    }

    /// Records `facet == truth`; returns `false` if this contradicts an existing fact.
    fn assume(&mut self, facet: Facet, truth: bool) -> bool {
        if self.facet(facet).is_some_and(|known| known != truth) {
            return false;
        }
        let slot = match facet {
            Facet::Integer => &mut self.integer,
            Facet::Signed => &mut self.signed,
            Facet::FixedWidth => &mut self.fixed_width,
            Facet::Qualified => &mut self.qualified,
        };
        *slot = Some(truth);
        true
    }
}

/// Type written as a static call argument: either a full type reference or a
/// resolved symbol (for contract-clause calls where preparation kept only the symbol).
#[derive(Debug, Clone, Copy)]
pub(in crate::read) enum Written {
    Reference(TypeReferenceHandle),
    Symbol(SymbolHandle),
}

/// One of five disjoint families partitioning all Omega types for integer
/// classification without enumerating widths.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CarrierFamily {
    Fixed(IntegerSign),
    Unbounded(IntegerSign),
    Other,
}

impl CarrierFamily {
    pub(crate) const ALL: [Self; 5] = [
        Self::Fixed(IntegerSign::Signed),
        Self::Fixed(IntegerSign::Unsigned),
        Self::Unbounded(IntegerSign::Signed),
        Self::Unbounded(IntegerSign::Unsigned),
        Self::Other,
    ];

    pub(crate) const fn facts(self) -> CarrierFacts {
        match self {
            Self::Fixed(sign) => CarrierFacts {
                integer: Some(true),
                signed: Some(matches!(sign, IntegerSign::Signed)),
                fixed_width: Some(true),
                qualified: None,
            },
            Self::Unbounded(sign) => CarrierFacts {
                integer: Some(true),
                signed: Some(matches!(sign, IntegerSign::Signed)),
                fixed_width: Some(false),
                qualified: None,
            },
            Self::Other => CarrierFacts::NOT_INTEGER,
        }
    }

    pub(crate) const fn is_integer(self) -> bool {
        !matches!(self, Self::Other)
    }
}

/// Binding for a type parameter during static proposition evaluation: a value
/// type in `Program::scope`, a type argument at a call site, or a closed
/// family being tested for eligibility.
#[derive(Debug, Clone, Copy)]
pub(in crate::read) enum Bound {
    Value(ValueType),
    Written(Written),
    Facts(CarrierFacts),
}

/// Type-parameter scope for evaluating a static proposition: the current
/// machine (`Own`) or a callee's contract at a call site (`Callee`).
#[derive(Debug, Clone, Copy)]
pub(in crate::read) enum Scope<'s> {
    Own,
    Callee(&'s [(SymbolHandle, Bound)]),
}

impl Program<'_> {
    /// What `symbol` stands for in `scope`, if it is a type parameter there.
    pub(in crate::read) fn bound(&self, scope: Scope<'_>, symbol: SymbolHandle) -> Option<Bound> {
        match scope {
            Scope::Own => self
                .scope
                .iter()
                .find(|(binder, _)| *binder == symbol)
                .map(|(_, value_type)| Bound::Value(*value_type)),
            Scope::Callee(bindings) => bindings
                .iter()
                .find(|(binder, _)| *binder == symbol)
                .map(|(_, bound)| *bound),
        }
    }

    /// Resolves a written type in `scope`, unwrapping domain constraints and
    /// substituting parameters from the caller's scope (never the callee's).
    pub(in crate::read) fn resolve_written(&self, scope: Scope<'_>, written: Written) -> Bound {
        self.resolve_written_with_qualification(scope, written).0
    }

    /// Like `resolve_written`, also reporting whether a non-empty domain or
    /// policy constraint was unwrapped and whether the resolved parameter has
    /// open qualification (`open_qualification_params`).
    fn resolve_written_with_qualification(
        &self,
        scope: Scope<'_>,
        written: Written,
    ) -> (Bound, bool, bool) {
        let mut saw_constraint = false;
        let symbol = match written {
            Written::Symbol(symbol) => symbol,
            Written::Reference(mut handle) => {
                let types = &self.typed.type_reference_table;
                loop {
                    if !handle.is_valid() || !types.contains_type_reference(handle) {
                        return (
                            Bound::Written(Written::Reference(handle)),
                            saw_constraint,
                            false,
                        );
                    }
                    match types.type_reference(handle) {
                        TypeReferenceNode::Constrained {
                            base_type,
                            constraints,
                        } => {
                            if !constraints.is_empty() {
                                saw_constraint = true;
                            }
                            handle = *base_type;
                        }
                        TypeReferenceNode::Named { symbol, .. } => break *symbol,
                        _ => {
                            return (
                                Bound::Written(Written::Reference(handle)),
                                saw_constraint,
                                false,
                            );
                        }
                    }
                }
            }
        };
        let open_here =
            matches!(scope, Scope::Own) && self.open_qualification_params.contains(&symbol);
        match self.bound(scope, symbol) {
            Some(Bound::Written(inner)) => {
                let (bound, inner_constraint, inner_open) =
                    self.resolve_written_with_qualification(Scope::Own, inner);
                (
                    bound,
                    saw_constraint || inner_constraint,
                    open_here || inner_open,
                )
            }
            Some(bound) => (bound, saw_constraint, open_here),
            None => (
                Bound::Written(Written::Symbol(symbol)),
                saw_constraint,
                open_here,
            ),
        }
    }

    /// Returns the integer-family facts for a value type, recording whether it
    /// carries any domain or arithmetic-policy qualification.
    pub(in crate::read) fn value_carrier(&self, value_type: ValueType) -> CarrierFacts {
        match value_type {
            ValueType::Scalar(ScalarType::Integer(integer), qualification)
                if !integer.is_address() =>
            {
                CarrierFacts::integer(
                    integer.sign(),
                    integer.carrier() == IntegerCarrier::Fixed,
                    Some(!qualification.is_none()),
                )
            }
            ValueType::Scalar(_, qualification) | ValueType::Record(_, qualification, _) => {
                CarrierFacts {
                    qualified: Some(!qualification.is_none()),
                    ..CarrierFacts::NOT_INTEGER
                }
            }
            ValueType::Rigid(rigid) => self
                .rigid_carriers
                .iter()
                .find(|(known, _)| *known == rigid)
                .map(|(_, facts)| *facts)
                .unwrap_or_default(),
        }
    }

    /// Returns the integer-family facts of a written type in `scope`, or `None`
    /// if unresolved. Builtin and width-applied integers (`u<N>`) are fixed-width;
    /// bare `i`/`u` are unbounded; data types are non-integers.
    pub(in crate::read) fn written_carrier(
        &self,
        scope: Scope<'_>,
        written: Written,
    ) -> Option<CarrierFacts> {
        let (resolved, saw_constraint, open_qualification) =
            self.resolve_written_with_qualification(scope, written);
        let apply = |mut facts: CarrierFacts| {
            if saw_constraint {
                facts.qualified = Some(true);
            } else if open_qualification {
                facts.qualified = None;
            }
            facts
        };
        let symbol = match resolved {
            Bound::Value(value_type) => return Some(apply(self.value_carrier(value_type))),
            Bound::Facts(facts) => return Some(apply(facts)),
            Bound::Written(Written::Symbol(symbol)) => symbol,
            Bound::Written(Written::Reference(handle)) => {
                let types = &self.typed.type_reference_table;
                if !handle.is_valid() || !types.contains_type_reference(handle) {
                    return None;
                }
                let facts = match types.type_reference(handle) {
                    TypeReferenceNode::Generic { base_symbol, .. } => {
                        if let Some(sign) = self.typed.symbols.integer_family(*base_symbol) {
                            CarrierFacts::integer(integer_sign(sign), true, Some(false))
                        } else if self.is_data(*base_symbol) {
                            CarrierFacts {
                                qualified: Some(false),
                                ..CarrierFacts::NOT_INTEGER
                            }
                        } else {
                            return None;
                        }
                    }
                    TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Unit => CarrierFacts {
                        qualified: Some(false),
                        ..CarrierFacts::NOT_INTEGER
                    },
                    TypeReferenceNode::Named { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::ConstExpression(_) => return None,
                };
                return Some(apply(facts));
            }
        };
        if !symbol.is_valid() {
            return None;
        }
        if let Some(atom) = self.typed.symbols.builtin_type_atom(symbol) {
            let facts = match atom {
                BuiltinTypeAtom::Integer(carrier) => {
                    CarrierFacts::integer(integer_sign(carrier.sign()), true, Some(false))
                }
                BuiltinTypeAtom::UnboundedInteger(sign) => {
                    CarrierFacts::integer(integer_sign(sign), false, Some(false))
                }
                _ => CarrierFacts {
                    qualified: Some(false),
                    ..CarrierFacts::NOT_INTEGER
                },
            };
            return Some(apply(facts));
        }
        if let Some(sign) = self.typed.symbols.integer_family(symbol) {
            return Some(apply(CarrierFacts::integer(
                integer_sign(sign),
                false,
                Some(false),
            )));
        }
        if let Some(alias) = self
            .typed
            .type_aliases()
            .iter()
            .find(|alias| alias.symbol == symbol)
            && alias.type_parameters.is_empty()
        {
            return self
                .written_carrier(Scope::Own, Written::Reference(alias.expansion))
                .map(apply);
        }
        self.is_data(symbol).then(|| {
            apply(CarrierFacts {
                qualified: Some(false),
                ..CarrierFacts::NOT_INTEGER
            })
        })
    }

    fn is_data(&self, symbol: SymbolHandle) -> bool {
        symbol.is_valid() && self.typed.symbols.get(symbol).kind == SymbolKind::Data
    }

    /// The callee a call names: the machine, for a call of its entry state.
    pub(in crate::read) fn called_machine(
        &self,
        call: &TableCallExpression,
    ) -> Option<&crate::source_state::machine::Machine> {
        let symbols = &self.typed.symbols;
        if !call.target_symbol.is_valid() {
            return None;
        }
        let owner = match symbols.get(call.target_symbol).kind {
            SymbolKind::State => symbols.get(call.target_symbol).parent,
            _ => call.target_symbol,
        };
        self.typed.machine_by_symbol(owner)
    }

    /// Returns true if `call` invokes the integer-kind metadata query
    /// (`CoreVocabulary`), including specializations generated by stage 04.
    pub(in crate::read) fn is_carrier_query(&self, call: &TableCallExpression) -> bool {
        use language_core::core_vocabulary::{CoreVocabulary, IntegerCarrierDeclaration};
        self.called_machine(call).is_some_and(|machine| {
            self.typed.core_vocabulary(machine.symbol)
                == Some(CoreVocabulary::IntegerCarrier(
                    IntegerCarrierDeclaration::Query,
                ))
        })
    }

    /// Returns true if `call` invokes `integer::bounds<T>()` (`CoreVocabulary`),
    /// including specializations generated by stage 04.
    pub(in crate::read) fn is_bounds_query(&self, call: &TableCallExpression) -> bool {
        use language_core::core_vocabulary::{CoreVocabulary, IntegerCarrierDeclaration};
        self.called_machine(call).is_some_and(|machine| {
            self.typed.core_vocabulary(machine.symbol)
                == Some(CoreVocabulary::IntegerCarrier(
                    IntegerCarrierDeclaration::BoundsQuery,
                ))
        })
    }

    /// Whether `call` is one of `core/integer/integer.omg`'s checked
    /// mathematical integer operations (`quotient` or `remainder`), by its
    /// exact toolchain declaration identity.
    pub(in crate::read) fn integer_math_operation(
        &self,
        call: &TableCallExpression,
    ) -> Option<language_core::core_vocabulary::IntegerMathDeclaration> {
        use language_core::core_vocabulary::CoreVocabulary;
        self.called_machine(call).and_then(|machine| {
            match self.typed.core_vocabulary(machine.symbol) {
                Some(CoreVocabulary::IntegerMath(operation)) => Some(operation),
                _ => None,
            }
        })
    }

    /// Returns the callee's type-parameter bindings from the authored call or
    /// stage-04 specialization, falling back to positional arguments for
    /// contract clauses where preparation recorded no binding rows.
    pub(in crate::read) fn call_bindings(
        &self,
        call: &TableCallExpression,
    ) -> Option<Vec<(SymbolHandle, Written)>> {
        let table = &self.typed.expression_table;
        let machine = self.called_machine(call)?;
        let application = if call.authored_machine_application.is_valid() {
            call.authored_machine_application
        } else {
            self.typed
                .machine_specialization(machine.symbol)?
                .binding_application
        };
        if !application.is_valid() {
            return None;
        }
        let bindings = table.static_machine_application_bindings(application);
        if !bindings.is_empty() {
            return bindings
                .iter()
                .map(|binding| match binding.value {
                    StaticMachineBindingValue::Type(handle) => {
                        Some((binding.parameter, Written::Reference(handle)))
                    }
                    _ => None,
                })
                .collect();
        }
        let parameters = self.typed.machine_type_parameters(machine);
        let arguments = table.static_machine_application_arguments(application);
        if parameters.len() != arguments.len()
            || parameters.iter().any(|parameter| {
                parameter.kind != crate::source_state::data::TypeParameterKind::Type
            })
        {
            return None;
        }
        parameters
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| {
                let written = if argument.type_reference.is_valid() {
                    Written::Reference(argument.type_reference)
                } else if argument.symbol.is_valid()
                    && argument.path.len() == 1
                    && argument.application.is_none()
                {
                    Written::Symbol(argument.symbol)
                } else {
                    return None;
                };
                Some((parameter.symbol, written))
            })
            .collect()
    }

    /// Returns the single type-parameter binding for a 1-parameter carrier or
    /// bounds query without allocating a temporary `Vec`.
    fn single_call_binding(&self, call: &TableCallExpression) -> Option<Written> {
        let table = &self.typed.expression_table;
        let machine = self.called_machine(call)?;
        let application = if call.authored_machine_application.is_valid() {
            call.authored_machine_application
        } else {
            self.typed
                .machine_specialization(machine.symbol)?
                .binding_application
        };
        if !application.is_valid() {
            return None;
        }
        let bindings = table.static_machine_application_bindings(application);
        if !bindings.is_empty() {
            let [binding] = bindings else {
                return None;
            };
            return match binding.value {
                StaticMachineBindingValue::Type(handle) => Some(Written::Reference(handle)),
                _ => None,
            };
        }
        let parameters = self.typed.machine_type_parameters(machine);
        if parameters.len() != 1 {
            return None;
        }
        let parameter = parameters.iter().next()?;
        let [argument] = table.static_machine_application_arguments(application) else {
            return None;
        };
        if parameter.kind != crate::source_state::data::TypeParameterKind::Type {
            return None;
        }
        if argument.type_reference.is_valid() {
            Some(Written::Reference(argument.type_reference))
        } else if argument.symbol.is_valid()
            && argument.path.len() == 1
            && argument.application.is_none()
        {
            Some(Written::Symbol(argument.symbol))
        } else {
            None
        }
    }

    /// Extracts `(X, facet)` when `expression` is `integer::carrier::<X>().field`.
    fn carrier_read(&self, expression: ExpressionHandle) -> Option<(Written, Facet)> {
        let table = &self.typed.expression_table;
        if !expression.is_valid() {
            return None;
        }
        let ExpressionNode::Member(member) = table.expression(expression) else {
            return None;
        };
        if !member.receiver.is_valid() || member.case_variant.is_some() {
            return None;
        }
        let facet = Facet::of_field(member.member.as_str())?;
        let ExpressionNode::Call(call) = table.expression(member.receiver) else {
            return None;
        };
        if !self.is_carrier_query(call)
            || call.receiver.is_valid()
            || !table.expression_handles(call.arguments).is_empty()
        {
            return None;
        }
        let argument = self.single_call_binding(call)?;
        Some((argument, facet))
    }

    /// Extracts `X` when `expression` is `integer::carrier::<X>().width_bits`.
    pub(in crate::read) fn carrier_width_read(
        &self,
        expression: ExpressionHandle,
    ) -> Option<Written> {
        let table = &self.typed.expression_table;
        if !expression.is_valid() {
            return None;
        }
        let ExpressionNode::Member(member) = table.expression(expression) else {
            return None;
        };
        if !member.receiver.is_valid()
            || member.case_variant.is_some()
            || member.member.as_str() != "width_bits"
        {
            return None;
        }
        let ExpressionNode::Call(call) = table.expression(member.receiver) else {
            return None;
        };
        if !self.is_carrier_query(call)
            || call.receiver.is_valid()
            || !table.expression_handles(call.arguments).is_empty()
        {
            return None;
        }
        self.single_call_binding(call)
    }

    /// Extracts `(X, endpoint)` when `expression` is `integer::bounds::<X>().minimum`
    /// or `integer::bounds::<X>().maximum`.
    pub(in crate::read) fn bounds_endpoint_read(
        &self,
        expression: ExpressionHandle,
    ) -> Option<(Written, BoundsEndpoint)> {
        let table = &self.typed.expression_table;
        if !expression.is_valid() {
            return None;
        }
        let ExpressionNode::Member(member) = table.expression(expression) else {
            return None;
        };
        if !member.receiver.is_valid() || member.case_variant.is_some() {
            return None;
        }
        let endpoint = BoundsEndpoint::of_field(member.member.as_str())?;
        let ExpressionNode::Call(call) = table.expression(member.receiver) else {
            return None;
        };
        if !self.is_bounds_query(call)
            || call.receiver.is_valid()
            || !table.expression_handles(call.arguments).is_empty()
        {
            return None;
        }
        let argument = self.single_call_binding(call)?;
        Some((argument, endpoint))
    }

    /// Resolves `written` in `scope` to its fixed-width `IntegerType` (concrete
    /// or parameterized width), returning `None` for unbounded, noninteger, or
    /// still-rigid types.
    pub(in crate::read) fn resolve_fixed_integer(
        &self,
        id: MachineId,
        scope: Scope<'_>,
        written: Written,
    ) -> Option<semantic_vocabulary::IntegerType> {
        match self.resolve_written(scope, written) {
            Bound::Value(ValueType::Scalar(ScalarType::Integer(integer), _))
                if integer.carrier() == IntegerCarrier::Fixed =>
            {
                Some(integer)
            }
            Bound::Written(Written::Symbol(symbol)) if symbol.is_valid() => {
                if let Some(BuiltinTypeAtom::Integer(carrier)) =
                    self.typed.symbols.builtin_type_atom(symbol)
                {
                    return semantic_vocabulary::IntegerType::from_fixed(carrier);
                }
                if let Some(alias) = self
                    .typed
                    .type_aliases()
                    .iter()
                    .find(|alias| alias.symbol == symbol)
                    && alias.type_parameters.is_empty()
                {
                    return self.resolve_fixed_integer(
                        id,
                        Scope::Own,
                        Written::Reference(alias.expansion),
                    );
                }
                None
            }
            Bound::Written(Written::Reference(handle)) if handle.is_valid() => {
                match self.scalar_type(id, handle) {
                    Ok(ScalarType::Integer(integer))
                        if integer.carrier() == IntegerCarrier::Fixed =>
                    {
                        Some(integer)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Whether `machine`'s `requires` clauses establish `!carrier::<parameter>().qualified`.
    pub(in crate::read) fn machine_requires_unqualified(
        &self,
        machine: &crate::source_state::machine::Machine,
        parameter: SymbolHandle,
    ) -> bool {
        use crate::source_state::signature::SignatureContractKind;
        let Some(contracts) = self.typed.signature_contracts.span(machine.contracts) else {
            return false;
        };
        for contract in contracts {
            if contract.kind != SignatureContractKind::Requires {
                continue;
            }
            let Some(facts) = self.typed.proof_facts.span(contract.facts) else {
                continue;
            };
            for fact in facts {
                if let crate::source_state::domain::ProofFact::Expression(expression) = fact
                    && self.premise_asserts_unqualified(Scope::Own, *expression, true, parameter)
                {
                    return true;
                }
            }
        }
        false
    }

    fn premise_asserts_unqualified(
        &self,
        scope: Scope<'_>,
        expression: ExpressionHandle,
        truth: bool,
        parameter: SymbolHandle,
    ) -> bool {
        use crate::source_state::expression::{BinaryOperator, UnaryOperator};
        if !expression.is_valid() {
            return false;
        }
        if let Some((argument, Facet::Qualified)) = self.carrier_read(expression) {
            return !truth && self.written_names_parameter(scope, argument, parameter);
        }
        match self.typed.expression_table.expression(expression) {
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And && truth => {
                self.premise_asserts_unqualified(scope, binary.left, true, parameter)
                    || self.premise_asserts_unqualified(scope, binary.right, true, parameter)
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                self.premise_asserts_unqualified(scope, unary.operand, !truth, parameter)
            }
            ExpressionNode::Call(call) if truth => {
                self.contract_value(scope, call)
                    .is_some_and(|(bindings, stated)| {
                        self.premise_asserts_unqualified(
                            Scope::Callee(&bindings),
                            stated,
                            true,
                            parameter,
                        )
                    })
            }
            _ => false,
        }
    }

    /// Resolves `carrier::<T>().width_bits`, `bounds::<T>().minimum`/`.maximum`,
    /// or a statically satisfied zero-argument query call whose `ensures` reads
    /// one of those on a `WidthParameter` owned by `id`.
    pub(in crate::read) fn resolve_carrier_query(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        source: crate::SourceOrigin,
    ) -> Checked<Option<CarrierQuery>> {
        use semantic_vocabulary::IntegerWidth;
        if !expression.is_valid() {
            return Ok(None);
        }
        let require_own_width = |param: semantic_vocabulary::WidthParameter| {
            if param.owner != id {
                return Err(crate::read::refuse_at(
                    id,
                    crate::Unserved::Type("integer width parameter from an enclosing caller"),
                ));
            }
            Ok(param)
        };
        let table = &self.typed.expression_table;
        match table.expression(expression) {
            ExpressionNode::Member(_) => {
                if let Some(written) = self.carrier_width_read(expression) {
                    let query = match self.resolve_fixed_integer(id, Scope::Own, written) {
                        Some(integer) => match integer.width() {
                            Some(IntegerWidth::Bits(bits)) => {
                                CarrierQuery::WidthBits(u64::from(bits))
                            }
                            Some(IntegerWidth::Parameter(param)) => {
                                CarrierQuery::WidthParam(require_own_width(param)?)
                            }
                            None => CarrierQuery::WidthBits(0),
                        },
                        None => CarrierQuery::WidthBits(0),
                    };
                    return Ok(Some(query));
                }
                if let Some((written, endpoint)) = self.bounds_endpoint_read(expression) {
                    let integer = self
                        .resolve_fixed_integer(id, Scope::Own, written)
                        .ok_or_else(|| {
                            crate::reject(
                                id,
                                source,
                                "integer bounds query requires an unqualified fixed-width integer type",
                            )
                        })?;
                    if let Some(IntegerWidth::Parameter(param)) = integer.width() {
                        require_own_width(param)?;
                    }
                    return Ok(Some(CarrierQuery::Bounds { integer, endpoint }));
                }
            }
            ExpressionNode::Call(call) => {
                let Some((bindings, stated)) = self.contract_value_inner(Scope::Own, call, true)
                else {
                    return Ok(None);
                };
                let target = self.called_machine(call).map(|machine| machine.symbol);
                if let Some(written) = self.carrier_width_read(stated)
                    && let Some(integer) =
                        self.resolve_fixed_integer(id, Scope::Callee(&bindings), written)
                    && let Some(IntegerWidth::Parameter(param)) = integer.width()
                    && param.owner == id
                {
                    if let Some(target) = target {
                        self.visible_to(id, target)?;
                    }
                    return Ok(Some(CarrierQuery::WidthParam(param)));
                }
                if let Some((written, endpoint)) = self.bounds_endpoint_read(stated)
                    && let Some(integer) =
                        self.resolve_fixed_integer(id, Scope::Callee(&bindings), written)
                    && matches!(
                        integer.width(),
                        Some(IntegerWidth::Parameter(param)) if param.owner == id
                    )
                {
                    if let Some(target) = target {
                        self.visible_to(id, target)?;
                    }
                    return Ok(Some(CarrierQuery::Bounds { integer, endpoint }));
                }
            }
            _ => {}
        }
        Ok(None)
    }

    /// Lowers a resolved `CarrierQuery` to a body expression.
    pub(in crate::read) fn carrier_query_expression(
        &self,
        id: MachineId,
        query: CarrierQuery,
        source: crate::SourceOrigin,
    ) -> Checked<crate::body::Expression> {
        use crate::body::{Expression, ExpressionKind, Policy, Strict};
        use semantic_vocabulary::{IntegerType, IntegerValue, IntegerWidth};
        let u64_int = IntegerType::width_binder();
        let u64_type = ValueType::plain(ScalarType::Integer(u64_int));
        let wrap = |kind, result| Expression {
            call_context: None,
            kind,
            result: Some(result),
            source,
        };
        match query {
            CarrierQuery::WidthBits(bits) => Ok(wrap(
                ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(bits))),
                u64_type,
            )),
            CarrierQuery::WidthParam(param) => Ok(wrap(
                ExpressionKind::Slot(self.width_parameter_slot(id, param)?),
                u64_type,
            )),
            CarrierQuery::Bounds { integer, endpoint } => {
                let target_type = ValueType::plain(ScalarType::Integer(integer));
                match integer.width() {
                    Some(IntegerWidth::Bits(_)) => {
                        let small = match endpoint {
                            BoundsEndpoint::Minimum => integer.minimum_value(),
                            BoundsEndpoint::Maximum => integer.maximum_value(),
                        };
                        if let Some(value) = small {
                            return Ok(wrap(ExpressionKind::Integer(value), target_type));
                        }
                        let wide =
                            concrete_endpoint_bigint(integer, endpoint).ok_or_else(|| {
                                crate::reject(
                                    id,
                                    source,
                                    "fixed-width integer exceeds compiler resource limit",
                                )
                            })?;
                        Ok(wrap(
                            ExpressionKind::WideInteger(Box::new(wide)),
                            target_type,
                        ))
                    }
                    Some(IntegerWidth::Parameter(param)) => {
                        let cast_const = |value: IntegerValue, small_int: IntegerType| {
                            let small_type = ValueType::plain(ScalarType::Integer(small_int));
                            wrap(
                                ExpressionKind::Cast(Box::new(wrap(
                                    ExpressionKind::Integer(value),
                                    small_type,
                                ))),
                                target_type,
                            )
                        };
                        match (integer.sign(), endpoint) {
                            (IntegerSign::Unsigned, BoundsEndpoint::Minimum) => {
                                Ok(cast_const(IntegerValue::Unsigned(0), u64_int))
                            }
                            (IntegerSign::Unsigned, BoundsEndpoint::Maximum) => {
                                let zero = cast_const(IntegerValue::Unsigned(0), u64_int);
                                Ok(wrap(
                                    ExpressionKind::BitwiseNot(Box::new(zero)),
                                    target_type,
                                ))
                            }
                            (IntegerSign::Signed, BoundsEndpoint::Minimum) => {
                                let i64_int = IntegerType::new(IntegerSign::Signed, 64)
                                    .expect("i64 is a fixed integer carrier");
                                let neg_one = cast_const(IntegerValue::Signed(-1), i64_int);
                                let width_slot = self.width_parameter_slot(id, param)?;
                                let width_expr = wrap(ExpressionKind::Slot(width_slot), u64_type);
                                let one_expr = wrap(
                                    ExpressionKind::Integer(IntegerValue::Unsigned(1)),
                                    u64_type,
                                );
                                let shift = wrap(
                                    ExpressionKind::Strict {
                                        operation: Strict::Subtract,
                                        policy: None,
                                        left: Box::new(width_expr),
                                        right: Box::new(one_expr),
                                    },
                                    u64_type,
                                );
                                Ok(wrap(
                                    ExpressionKind::Strict {
                                        operation: Strict::ShiftLeft,
                                        policy: Some(Policy::Wrapping),
                                        left: Box::new(neg_one),
                                        right: Box::new(shift),
                                    },
                                    target_type,
                                ))
                            }
                            (IntegerSign::Signed, BoundsEndpoint::Maximum) => {
                                let min_expr = self.carrier_query_expression(
                                    id,
                                    CarrierQuery::Bounds {
                                        integer,
                                        endpoint: BoundsEndpoint::Minimum,
                                    },
                                    source,
                                )?;
                                Ok(wrap(
                                    ExpressionKind::BitwiseNot(Box::new(min_expr)),
                                    target_type,
                                ))
                            }
                        }
                    }
                    None => Err(crate::reject(
                        id,
                        source,
                        "integer bounds query requires an unqualified fixed-width integer type",
                    )),
                }
            }
        }
    }

    fn width_parameter_slot(
        &self,
        id: MachineId,
        param: semantic_vocabulary::WidthParameter,
    ) -> Checked<usize> {
        let signature = self
            .signatures
            .get(id)
            .ok_or_else(|| crate::publication::identity(id, "missing signature for width slot"))?;
        let values = crate::body::formal_values(
            signature.parameters.iter().enumerate().map(|(pos, ty)| {
                (
                    *ty,
                    signature.is_erased(pos),
                    signature.borrowed(pos).is_some(),
                )
            }),
            signature.result,
        );
        values
            .iter()
            .position(|value| *value == Some(param.value))
            .ok_or_else(|| crate::publication::identity(id, "width parameter without a slot"))
    }

    /// Evaluates `integer::carrier::<X>().field` in `scope`: returns
    /// `Some(None)` if `X` leaves that facet open, or `None` if not such a read.
    pub(in crate::read) fn carrier_member(
        &self,
        scope: Scope<'_>,
        expression: ExpressionHandle,
    ) -> Option<Option<bool>> {
        let (argument, facet) = self.carrier_read(expression)?;
        Some(self.written_carrier(scope, argument)?.facet(facet))
    }

    /// Extracts integer-family premises for rigid type parameters from a
    /// generic check form's `requires` clauses. Only conjunctions of facets
    /// (direct or via a callee's `ensures`) contribute; other clauses leave
    /// requirements unproved.
    pub(in crate::read) fn assume_premises(
        &mut self,
        id: MachineId,
        clauses: &[ExpressionHandle],
    ) -> Checked<()> {
        self.rigid_carriers.clear();
        let mut taught = Vec::new();
        for clause in clauses {
            self.premise(Scope::Own, *clause, true, &mut taught);
        }
        for (rigid, facet, truth) in taught {
            let position = match self
                .rigid_carriers
                .iter()
                .position(|(known, _)| *known == rigid)
            {
                Some(position) => position,
                None => {
                    self.rigid_carriers.push((rigid, CarrierFacts::default()));
                    self.rigid_carriers.len() - 1
                }
            };
            if !self.rigid_carriers[position].1.assume(facet, truth) {
                return Err(crate::reject(
                    id,
                    crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    "integer carrier premises that contradict each other",
                ));
            }
        }
        Ok(())
    }

    /// The facets `expression` asserts to have `truth`, by the rigid type
    /// parameter each is about.
    fn premise(
        &self,
        scope: Scope<'_>,
        expression: ExpressionHandle,
        truth: bool,
        taught: &mut Vec<(RigidType, Facet, bool)>,
    ) {
        use crate::source_state::expression::{BinaryOperator, UnaryOperator};
        if !expression.is_valid() {
            return;
        }
        if let Some((argument, facet)) = self.carrier_read(expression) {
            if let Bound::Value(ValueType::Rigid(rigid)) = self.resolve_written(scope, argument) {
                taught.push((rigid, facet, truth));
            }
            return;
        }
        match self.typed.expression_table.expression(expression) {
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And && truth => {
                self.premise(scope, binary.left, true, taught);
                self.premise(scope, binary.right, true, taught);
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                self.premise(scope, unary.operand, !truth, taught);
            }
            ExpressionNode::Call(call) if truth => {
                if let Some((bindings, stated)) = self.contract_value(scope, call) {
                    self.premise(Scope::Callee(&bindings), stated, true, taught);
                }
            }
            _ => {}
        }
    }

    /// Returns type bindings and `E` when `call` takes no value arguments and
    /// calls a terminating, non-crashing machine with no `requires` and a
    /// single `ensures result == E`. Returns `None` otherwise.
    pub(in crate::read) fn contract_value(
        &self,
        scope: Scope<'_>,
        call: &TableCallExpression,
    ) -> Option<(Vec<(SymbolHandle, Bound)>, ExpressionHandle)> {
        self.contract_value_inner(scope, call, false)
    }

    fn contract_value_inner(
        &self,
        scope: Scope<'_>,
        call: &TableCallExpression,
        admit_satisfied_requires: bool,
    ) -> Option<(Vec<(SymbolHandle, Bound)>, ExpressionHandle)> {
        use crate::read::types::{Reading, TypeTruth};
        use crate::source_state::expression::BinaryOperator;
        use crate::source_state::signature::SignatureContractKind;
        let typed = self.typed;
        let table = &typed.expression_table;
        if call.receiver.is_valid()
            || !table.expression_handles(call.arguments).is_empty()
            || self.is_carrier_query(call)
            || self.is_bounds_query(call)
        {
            return None;
        }
        let machine = self.called_machine(call)?;
        let terminates = matches!(
            &machine.termination_plan.interface,
            source_declarations::TerminationInterface::Published(
                source_declarations::TerminationGuarantee::Terminates { premises }
            ) if premises.is_empty()
        );
        if !machine.declares_no_crash_route || !terminates {
            return None;
        }
        let parameters = typed.machine_type_parameters(machine);
        let mut bindings = Vec::with_capacity(parameters.len());
        if !parameters.is_empty() {
            let written = self.call_bindings(call)?;
            for parameter in parameters {
                let mut bound = written
                    .iter()
                    .filter(|(binder, _)| *binder == parameter.symbol);
                let (Some((_, argument)), None) = (bound.next(), bound.next()) else {
                    return None;
                };
                let bound = match scope {
                    Scope::Own => Bound::Written(*argument),
                    Scope::Callee(_) => {
                        let (resolved, saw_constraint, open_qualification) =
                            self.resolve_written_with_qualification(scope, *argument);
                        if saw_constraint || open_qualification {
                            let mut facts = match resolved {
                                Bound::Value(value_type) => self.value_carrier(value_type),
                                Bound::Written(inner) => {
                                    self.written_carrier(Scope::Own, inner).unwrap_or_default()
                                }
                                Bound::Facts(facts) => facts,
                            };
                            if saw_constraint {
                                facts.qualified = Some(true);
                            } else if open_qualification {
                                facts.qualified = None;
                            }
                            Bound::Facts(facts)
                        } else {
                            resolved
                        }
                    }
                };
                bindings.push((parameter.symbol, bound));
            }
        }
        let mut stated = None;
        for contract in typed.signature_contracts.span(machine.contracts)? {
            let facts = typed.proof_facts.span(contract.facts)?;
            match contract.kind {
                SignatureContractKind::Ensures => {}
                SignatureContractKind::Requires if admit_satisfied_requires => {
                    for fact in facts {
                        let crate::source_state::domain::ProofFact::Expression(expression) = fact
                        else {
                            return None;
                        };
                        if self.type_truth(Scope::Callee(&bindings), *expression, Reading::Stated)
                            != Some(TypeTruth::Known(true))
                        {
                            return None;
                        }
                    }
                    continue;
                }
                _ if facts.is_empty() => continue,
                _ => return None,
            }
            for fact in facts {
                let crate::source_state::domain::ProofFact::Expression(expression) = fact else {
                    return None;
                };
                let ExpressionNode::Binary(binary) = table.expression(*expression) else {
                    return None;
                };
                let is_result = |handle: ExpressionHandle| {
                    handle.is_valid()
                        && matches!(
                            table.expression(handle),
                            ExpressionNode::Name(path) if path.reserved_result_of.is_valid()
                        )
                };
                let value = match binary.operator {
                    BinaryOperator::Equal if is_result(binary.left) => binary.right,
                    BinaryOperator::Equal if is_result(binary.right) => binary.left,
                    _ => return None,
                };
                if stated.replace(value).is_some() {
                    return None;
                }
            }
        }
        Some((bindings, stated?))
    }

    /// Returns which of the five integer/other families `clauses` allow for
    /// `parameter`, evaluating top-level `&&` conjuncts independently.
    pub(crate) fn admitted_carrier_families(
        &self,
        parameter: SymbolHandle,
        clauses: &[ExpressionHandle],
    ) -> Vec<CarrierFamily> {
        use crate::read::types::{Reading, TypeTruth};
        use crate::source_state::expression::BinaryOperator;

        let table = &self.typed.expression_table;
        let mut conjuncts = Vec::new();
        for &clause in clauses {
            let mut pending = vec![clause];
            while let Some(current) = pending.pop() {
                if !current.is_valid() {
                    continue;
                }
                if let ExpressionNode::Binary(binary) = table.expression(current)
                    && binary.operator == BinaryOperator::And
                {
                    pending.push(binary.right);
                    pending.push(binary.left);
                } else {
                    conjuncts.push(current);
                }
            }
        }
        CarrierFamily::ALL
            .into_iter()
            .filter(|family| {
                let binding = [(parameter, Bound::Facts(family.facts()))];
                let scope = Scope::Callee(&binding);
                !conjuncts.iter().any(|conjunct| {
                    self.type_truth(scope, *conjunct, Reading::Clause)
                        == Some(TypeTruth::Known(false))
                })
            })
            .collect()
    }

    /// Whether any expression in `roots` reads an integer carrier facet of
    /// `parameter`, directly (`carrier::<T>().field`) or through a checked
    /// classifier's contract (`is_integer::<T>()`, etc.).
    pub(crate) fn expressions_read_carrier(
        &self,
        parameter: SymbolHandle,
        roots: &[ExpressionHandle],
    ) -> bool {
        let table = &self.typed.expression_table;
        let mut pending = roots.to_vec();
        while let Some(expression) = pending.pop() {
            if !expression.is_valid() {
                continue;
            }
            if let Some((argument, _)) = self.carrier_read(expression)
                && self.written_names_parameter(Scope::Own, argument, parameter)
            {
                return true;
            }
            if let Some(argument) = self.carrier_width_read(expression)
                && self.written_names_parameter(Scope::Own, argument, parameter)
            {
                return true;
            }
            if let Some((argument, _)) = self.bounds_endpoint_read(expression)
                && self.written_names_parameter(Scope::Own, argument, parameter)
            {
                return true;
            }
            match table.expression(expression) {
                ExpressionNode::Call(call) => {
                    if let Some((bindings, stated)) = self.contract_value(Scope::Own, call)
                        && self.contract_reads_carrier(&bindings, stated, parameter)
                    {
                        return true;
                    }
                    if call.receiver.is_valid() {
                        pending.push(call.receiver);
                    }
                    pending.extend_from_slice(table.expression_handles(call.arguments));
                }
                ExpressionNode::Binary(binary) => {
                    pending.push(binary.left);
                    pending.push(binary.right);
                }
                ExpressionNode::Unary(unary) => pending.push(unary.operand),
                ExpressionNode::Member(member) => pending.push(member.receiver),
                ExpressionNode::Block(block) => {
                    for statement in self.typed.statement_table.statements(block.statements) {
                        self.collect_statement_expressions(statement, &mut pending);
                    }
                    if block.tail.is_valid() {
                        pending.push(block.tail);
                    }
                }
                ExpressionNode::Match(matched) => {
                    for &capture in table.match_captures(*matched) {
                        if table.contains_value_capture(capture) {
                            let subject = table.value_capture(capture);
                            if subject.subject.is_valid() {
                                pending.push(subject.subject);
                            }
                        }
                    }
                    for arm in table.match_arms(matched.arms) {
                        if arm.guard.is_valid() {
                            pending.push(arm.guard);
                        }
                        if arm.value.is_valid() {
                            pending.push(arm.value);
                        }
                    }
                }
                ExpressionNode::Cast(cast) => pending.push(cast.value),
                _ => {}
            }
        }
        false
    }

    pub(crate) fn collect_statement_expressions(
        &self,
        statement: &crate::source_state::statement::StatementNode,
        pending: &mut Vec<ExpressionHandle>,
    ) {
        use crate::source_state::statement::{StatementNode, TransitionGuardNode};
        match statement {
            StatementNode::LocalData(local) => {
                if local.initial_value.is_valid() {
                    pending.push(local.initial_value);
                }
            }
            StatementNode::Assignment(assign) => {
                if assign.target.is_valid() {
                    pending.push(assign.target);
                }
                if assign.value.is_valid() {
                    pending.push(assign.value);
                }
            }
            StatementNode::Expression(expr)
            | StatementNode::Evaluate {
                expression: expr, ..
            } => {
                if expr.is_valid() {
                    pending.push(*expr);
                }
            }
            StatementNode::Call(call) => {
                pending.extend_from_slice(
                    self.typed
                        .statement_table
                        .expression_handles(call.arguments),
                );
            }
            StatementNode::Transition(transition) => {
                if let TransitionGuardNode::When(guard) = transition.guard
                    && guard.is_valid()
                {
                    pending.push(guard);
                }
            }
            _ => {}
        }
    }

    fn contract_reads_carrier(
        &self,
        bindings: &[(SymbolHandle, Bound)],
        expression: ExpressionHandle,
        parameter: SymbolHandle,
    ) -> bool {
        let table = &self.typed.expression_table;
        let scope = Scope::Callee(bindings);
        let mut pending = vec![expression];
        while let Some(current) = pending.pop() {
            if !current.is_valid() {
                continue;
            }
            if let Some((argument, _)) = self.carrier_read(current)
                && self.written_names_parameter(scope, argument, parameter)
            {
                return true;
            }
            if let Some(argument) = self.carrier_width_read(current)
                && self.written_names_parameter(scope, argument, parameter)
            {
                return true;
            }
            if let Some((argument, _)) = self.bounds_endpoint_read(current)
                && self.written_names_parameter(scope, argument, parameter)
            {
                return true;
            }
            match table.expression(current) {
                ExpressionNode::Binary(binary) => {
                    pending.push(binary.left);
                    pending.push(binary.right);
                }
                ExpressionNode::Unary(unary) => pending.push(unary.operand),
                ExpressionNode::Call(call) => {
                    if let Some((inner_bindings, inner_stated)) = self.contract_value(scope, call)
                        && self.contract_reads_carrier(&inner_bindings, inner_stated, parameter)
                    {
                        return true;
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn written_names_parameter(
        &self,
        scope: Scope<'_>,
        written: Written,
        parameter: SymbolHandle,
    ) -> bool {
        match self.resolve_written(scope, written) {
            Bound::Written(Written::Symbol(symbol)) => symbol == parameter,
            Bound::Written(Written::Reference(handle)) => {
                let types = &self.typed.type_reference_table;
                handle.is_valid()
                    && types.contains_type_reference(handle)
                    && matches!(
                        types.type_reference(types.unconstrained_type_reference(handle)),
                        TypeReferenceNode::Named { symbol, .. } if *symbol == parameter
                    )
            }
            _ => false,
        }
    }
}

pub(in crate::read) fn concrete_endpoint_bigint(
    integer: semantic_vocabulary::IntegerType,
    endpoint: BoundsEndpoint,
) -> Option<bignum::BigInt> {
    let bits = integer.bits()?;
    if bits == 0 || bits > semantic_vocabulary::MAXIMUM_FIXED_INTEGER_WIDTH {
        return None;
    }
    let bits = usize::from(bits);
    let one = bignum::BigInt::from_u64(1);
    Some(match (integer.sign(), endpoint) {
        (IntegerSign::Unsigned, BoundsEndpoint::Minimum) => bignum::BigInt::zero(),
        (IntegerSign::Unsigned, BoundsEndpoint::Maximum) => one.shl_bits(bits).sub(&one),
        (IntegerSign::Signed, BoundsEndpoint::Minimum) => one.shl_bits(bits - 1).negate(),
        (IntegerSign::Signed, BoundsEndpoint::Maximum) => one.shl_bits(bits - 1).sub(&one),
    })
}

fn integer_sign(sign: numerics::integer_carrier::IntegerSign) -> IntegerSign {
    match sign {
        numerics::integer_carrier::IntegerSign::Signed => IntegerSign::Signed,
        numerics::integer_carrier::IntegerSign::Unsigned => IntegerSign::Unsigned,
    }
}
