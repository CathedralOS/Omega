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
}

impl Facet {
    fn of_field(name: &str) -> Option<Self> {
        match name {
            "integer" => Some(Self::Integer),
            "signed" => Some(Self::Signed),
            "fixed_width" => Some(Self::FixedWidth),
            _ => None,
        }
    }
}

/// Known integer-family properties for a type. Closed types know every facet;
/// rigid type parameters know only what premises state (`None` otherwise).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct CarrierFacts {
    integer: Option<bool>,
    signed: Option<bool>,
    fixed_width: Option<bool>,
}

impl CarrierFacts {
    /// Facts for any type that is not a computational integer.
    const NOT_INTEGER: Self = Self {
        integer: Some(false),
        signed: Some(false),
        fixed_width: Some(false),
    };

    fn integer(sign: IntegerSign, fixed_width: bool) -> Self {
        Self {
            integer: Some(true),
            signed: Some(sign == IntegerSign::Signed),
            fixed_width: Some(fixed_width),
        }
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
            },
            Self::Unbounded(sign) => CarrierFacts {
                integer: Some(true),
                signed: Some(matches!(sign, IntegerSign::Signed)),
                fixed_width: Some(false),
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
        let symbol = match written {
            Written::Symbol(symbol) => symbol,
            Written::Reference(mut handle) => {
                let types = &self.typed.type_reference_table;
                loop {
                    if !handle.is_valid() || !types.contains_type_reference(handle) {
                        return Bound::Written(Written::Reference(handle));
                    }
                    match types.type_reference(handle) {
                        TypeReferenceNode::Constrained { base_type, .. } => handle = *base_type,
                        TypeReferenceNode::Named { symbol, .. } => break *symbol,
                        _ => return Bound::Written(Written::Reference(handle)),
                    }
                }
            }
        };
        match self.bound(scope, symbol) {
            Some(Bound::Written(inner)) => self.resolve_written(Scope::Own, inner),
            Some(bound) => bound,
            None => Bound::Written(Written::Symbol(symbol)),
        }
    }

    /// Returns the integer-family facts for a value type, ignoring domain qualifications.
    pub(in crate::read) fn value_carrier(&self, value_type: ValueType) -> CarrierFacts {
        match value_type {
            ValueType::Scalar(ScalarType::Integer(integer), _) if !integer.is_address() => {
                CarrierFacts::integer(integer.sign(), integer.carrier() == IntegerCarrier::Fixed)
            }
            ValueType::Scalar(..) | ValueType::Record(..) => CarrierFacts::NOT_INTEGER,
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
        let symbol = match self.resolve_written(scope, written) {
            Bound::Value(value_type) => return Some(self.value_carrier(value_type)),
            Bound::Facts(facts) => return Some(facts),
            Bound::Written(Written::Symbol(symbol)) => symbol,
            Bound::Written(Written::Reference(handle)) => {
                let types = &self.typed.type_reference_table;
                if !handle.is_valid() || !types.contains_type_reference(handle) {
                    return None;
                }
                return match types.type_reference(handle) {
                    TypeReferenceNode::Generic { base_symbol, .. } => {
                        if let Some(sign) = self.typed.symbols.integer_family(*base_symbol) {
                            Some(CarrierFacts::integer(integer_sign(sign), true))
                        } else {
                            self.is_data(*base_symbol)
                                .then_some(CarrierFacts::NOT_INTEGER)
                        }
                    }
                    TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Unit => Some(CarrierFacts::NOT_INTEGER),
                    TypeReferenceNode::Named { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::ConstExpression(_) => None,
                };
            }
        };
        if !symbol.is_valid() {
            return None;
        }
        if let Some(atom) = self.typed.symbols.builtin_type_atom(symbol) {
            return Some(match atom {
                BuiltinTypeAtom::Integer(carrier) => {
                    CarrierFacts::integer(integer_sign(carrier.sign()), true)
                }
                BuiltinTypeAtom::UnboundedInteger(sign) => {
                    CarrierFacts::integer(integer_sign(sign), false)
                }
                _ => CarrierFacts::NOT_INTEGER,
            });
        }
        if let Some(sign) = self.typed.symbols.integer_family(symbol) {
            return Some(CarrierFacts::integer(integer_sign(sign), false));
        }
        self.is_data(symbol).then_some(CarrierFacts::NOT_INTEGER)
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
        let ExpressionNode::Call(call) = table.expression(member.receiver) else {
            return None;
        };
        if !self.is_carrier_query(call)
            || call.receiver.is_valid()
            || !table.expression_handles(call.arguments).is_empty()
        {
            return None;
        }
        let facet = Facet::of_field(member.member.as_str())?;
        let [(_, argument)] = self.call_bindings(call)?[..] else {
            return None;
        };
        Some((argument, facet))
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
                return Err(crate::refuse(
                    id,
                    terminal_check_tables::Construct::Machine,
                    crate::Unserved::Contract(
                        "integer carrier premises that contradict each other",
                    ),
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
        use crate::source_state::expression::BinaryOperator;
        use crate::source_state::signature::SignatureContractKind;
        let typed = self.typed;
        let table = &typed.expression_table;
        if call.receiver.is_valid()
            || !table.expression_handles(call.arguments).is_empty()
            || self.is_carrier_query(call)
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
                bindings.push((parameter.symbol, self.resolve_written(scope, *argument)));
            }
        }
        let mut stated = None;
        for contract in typed.signature_contracts.span(machine.contracts)? {
            let facts = typed.proof_facts.span(contract.facts)?;
            match contract.kind {
                SignatureContractKind::Ensures => {}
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

fn integer_sign(sign: numerics::integer_carrier::IntegerSign) -> IntegerSign {
    match sign {
        numerics::integer_carrier::IntegerSign::Signed => IntegerSign::Signed,
        numerics::integer_carrier::IntegerSign::Unsigned => IntegerSign::Unsigned,
    }
}
