use crate::source_state::TypedTrees;
use crate::source_state::signature::StateParameter;
use crate::source_state::types::TypeReferenceHandle;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntrinsicRequirementKind {
    Operator,
    TopLevelRequirement,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntrinsicRequirement<'typed> {
    pub kind: IntrinsicRequirementKind,
    pub symbol: symbols::SymbolHandle,
    pub call_target: symbols::SymbolHandle,
    pub namespace: String,
    pub name: String,
    pub parameters: arena::RootRows<'typed, StateParameter>,
    pub return_type: TypeReferenceHandle,
    pub package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub requirement_identity: String,
    operator: Option<&'typed crate::source_state::operator::OperatorDefinition>,
}

impl<'typed> IntrinsicRequirement<'typed> {
    pub fn from_operator(
        typed: &'typed TypedTrees,
        operator: &'typed crate::source_state::operator::OperatorDefinition,
    ) -> Option<Self> {
        if !operator.is_boundary {
            return None;
        }
        if let Some(requirement) = typed.machine(operator.symbol) {
            return Self::from_requirement(typed, requirement);
        }
        let [namespace, name] = typed.operator_path_members(operator.name).as_array()?;
        let requirement_identity =
            crate::source_state::operator::boundary_operator_requirement_identity(typed, operator);
        if requirement_identity.is_empty() {
            return None;
        }
        Some(Self {
            kind: IntrinsicRequirementKind::Operator,
            symbol: operator.symbol,
            call_target: operator.symbol,
            namespace: namespace.as_str().to_owned(),
            name: name.as_str().to_owned(),
            parameters: typed.operator_parameters(operator),
            return_type: operator.return_type,
            package_identity: typed.symbols.symbol_package_identity(operator.symbol),
            requirement_identity,
            operator: Some(operator),
        })
    }

    pub fn from_requirement(
        typed: &'typed TypedTrees,
        requirement: &'typed crate::source_state::machine::Machine,
    ) -> Option<Self> {
        if requirement.supply_mode != source_declarations::MachineSupplyMode::TopLevelRequirement
            || requirement.body_is_present
            || !typed.machine_type_parameters(requirement).is_empty()
        {
            return None;
        }
        let [entry] = typed.machine_states(requirement).as_array()?;
        let parameters = typed.state_parameters(entry);
        let (namespace, name) = requirement.name.as_str().rsplit_once("::")?;
        if namespace.is_empty() || name.is_empty() || namespace.contains("::") {
            return None;
        }
        let requirement_identity = typed.machine_callable_identity_text(requirement)?;
        if requirement_identity.is_empty() {
            return None;
        }
        Some(Self {
            kind: IntrinsicRequirementKind::TopLevelRequirement,
            symbol: requirement.symbol,
            call_target: entry.symbol,
            namespace: namespace.to_owned(),
            name: name.to_owned(),
            parameters,
            return_type: entry.return_type,
            package_identity: typed.symbols.symbol_package_identity(requirement.symbol),
            requirement_identity,
            operator: typed.machine_token_binding_by_symbol(requirement.symbol),
        })
    }

    pub fn by_symbol(typed: &'typed TypedTrees, symbol: symbols::SymbolHandle) -> Option<Self> {
        if !symbol.is_valid() {
            return None;
        }
        if let Some(operator) = typed.operator_definition_by_symbol(symbol) {
            return Self::from_operator(typed, operator);
        }
        typed
            .machines()
            .iter()
            .find(|machine| {
                machine.symbol == symbol
                    || typed
                        .machine_states(machine)
                        .first()
                        .is_some_and(|entry| entry.symbol == symbol)
            })
            .and_then(|machine| Self::from_requirement(typed, machine))
    }

    pub fn contracts(
        &self,
        typed: &'typed TypedTrees,
    ) -> Option<arena::RootRows<'typed, crate::source_state::signature::SignatureContract>> {
        match self.kind {
            IntrinsicRequirementKind::Operator => self
                .operator
                .map(|operator| typed.operator_contracts(operator)),
            IntrinsicRequirementKind::TopLevelRequirement => typed
                .machine(self.symbol)
                .map(|machine| typed.machine_contracts(machine)),
        }
    }

    pub fn display(&self) -> String {
        format!("{}::{}", self.namespace, self.name)
    }

    pub fn as_operator(&self) -> Option<&'typed crate::source_state::operator::OperatorDefinition> {
        self.operator
    }

    pub fn schema_identity(&self) -> std::borrow::Cow<'_, str> {
        if self.kind == IntrinsicRequirementKind::Operator || self.operator.is_some() {
            std::borrow::Cow::Borrowed(&self.requirement_identity)
        } else {
            std::borrow::Cow::Owned(self.display())
        }
    }

    pub fn method_name(&self) -> &str {
        match self.kind {
            IntrinsicRequirementKind::Operator => "realize",
            IntrinsicRequirementKind::TopLevelRequirement => &self.name,
        }
    }
}
