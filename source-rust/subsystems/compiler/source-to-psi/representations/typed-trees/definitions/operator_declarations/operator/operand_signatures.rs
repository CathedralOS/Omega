use crate::source_state::TypedTrees;
use crate::source_state::declarations::operator::OperatorDefinition;
use crate::source_state::type_identity::TypeIdentityRequest;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use symbols::SymbolHandle;

pub fn operator_operand_signature(
    program: &TypedTrees,
    operator: &OperatorDefinition,
) -> Result<String, crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError> {
    operand_signature(
        program,
        program
            .operator_type_parameters(operator)
            .iter()
            .map(|parameter| parameter.symbol),
        program.operator_parameters(operator),
    )
}

pub(crate) fn operand_signature(
    program: &TypedTrees,
    declared: impl Iterator<Item = SymbolHandle>,
    parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
) -> Result<String, crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError> {
    if parameters.is_empty() {
        return Ok(String::new());
    }
    let mut normalizer = TypeParameterNormalizer::new(declared.collect());
    let mut callable_mask = 0u64;
    let mut callable_overflow = if parameters.len() > 64 {
        vec![false; parameters.len()]
    } else {
        Vec::new()
    };
    {
        let mut occurrences = OperandOccurrences {
            program,
            normalizer: &mut normalizer,
            active_types: Vec::new(),
            active_expressions: Vec::new(),
            active_signatures: Vec::new(),
            contains_callable: false,
        };
        for (index, parameter) in normalized_operand_parameters(parameters).enumerate() {
            occurrences.contains_callable = false;
            occurrences.reference(parameter.type_reference);
            if occurrences.contains_callable {
                if index < 64 {
                    callable_mask |= 1u64 << index;
                } else {
                    callable_overflow[index] = true;
                }
            }
        }
    }
    let binders = normalizer.bindings();
    let mut signature = String::new();
    for (index, parameter) in normalized_operand_parameters(parameters).enumerate() {
        if !program.contains_type_reference(parameter.type_reference) {
            return Err(
                crate::source_state::runtime_callable_identity::RuntimeCallableIdentityError::UnresolvedType,
            );
        }
        if index > 0 {
            signature.push_str(", ");
        }
        let contains_callable = if index < 64 {
            (callable_mask & (1u64 << index)) != 0
        } else {
            callable_overflow[index]
        };
        let request = TypeIdentityRequest {
            binders: &binders,
            ..TypeIdentityRequest::ordinary(parameter.type_reference)
        };
        if contains_callable {
            let text = program.runtime_callable_operand_shape(request)?;
            signature.push_str(&text);
        } else {
            let text = program.type_identity_request_text(request);
            signature.push_str(&text);
        }
    }
    Ok(signature)
}

pub(crate) fn normalized_operand_parameters(
    parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
) -> impl Iterator<Item = &crate::source_state::signature::StateParameter> {
    parameters.iter()
}

// Follow free occurrences in the callable's operand telescope, not its
// predicates or effects. Its own declarations shadow exact symbols;
// surrounding binders keep the order of their first free occurrence.
struct OperandOccurrences<'program, 'normalizer> {
    program: &'program TypedTrees,
    normalizer: &'normalizer mut TypeParameterNormalizer,
    active_types: Vec<TypeReferenceHandle>,
    active_expressions: Vec<crate::source_state::expression::ExpressionHandle>,
    active_signatures: Vec<&'program crate::source_state::signature::StateSignature>,
    contains_callable: bool,
}

impl<'program> OperandOccurrences<'program, '_> {
    fn reference(&mut self, reference: TypeReferenceHandle) {
        if self.contains_callable && self.normalizer.declared.is_empty() {
            return;
        }
        let program = self.program;
        if !program.contains_type_reference(reference) || self.active_types.contains(&reference) {
            return;
        }
        self.active_types.push(reference);
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Callable { contract } => {
                self.contains_callable = true;
                if !self.normalizer.declared.is_empty()
                    && program.runtime_callable_contracts.is_valid(*contract)
                {
                    self.signature(&program.runtime_callable_contracts.get(*contract).signature);
                }
            }
            TypeReferenceNode::Reference { referee, .. } => self.reference(*referee),
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                self.reference(*base_type);
                for constraint in program.type_reference_table.constraints(*constraints) {
                    if let crate::source_state::types::TypeConstraintNode::Domain(domain) =
                        constraint
                    {
                        self.normalizer.canonical_index(domain.symbol);
                        for argument in &domain.arguments {
                            self.reference(*argument);
                        }
                    }
                }
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                self.reference(*element_type);
                match length {
                    crate::source_state::types::FixedArrayLength::Literal(_) => {}
                    crate::source_state::types::FixedArrayLength::ConstParameter {
                        symbol, ..
                    } => {
                        self.normalizer.canonical_index(*symbol);
                    }
                    crate::source_state::types::FixedArrayLength::ConstCall { machine, .. } => {
                        self.normalizer.canonical_index(*machine);
                    }
                    crate::source_state::types::FixedArrayLength::Expression(value) => {
                        self.reference(*value)
                    }
                }
            }
            TypeReferenceNode::Slice { element_type } => self.reference(*element_type),
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } => {
                self.normalizer.canonical_index(*base_symbol);
                for argument in program.type_reference_handles(*arguments) {
                    self.reference(*argument);
                }
            }
            TypeReferenceNode::Named { symbol, .. } => {
                self.normalizer.canonical_index(*symbol);
            }
            TypeReferenceNode::ConstExpression(expression) => {
                crate::source_state::references::visit_expression(program, self, *expression);
            }
            TypeReferenceNode::Unit => {}
        }
        let extent = program
            .type_reference_table
            .array_extent_argument(reference);
        if extent.is_valid() {
            self.reference(extent);
        }
        for application in program
            .type_reference_table
            .type_alias_applications(reference)
        {
            for argument in program.type_reference_handles(application.arguments) {
                self.reference(*argument);
            }
        }
        self.active_types.pop();
    }

    fn signature(&mut self, signature: &'program crate::source_state::signature::StateSignature) {
        let program = self.program;
        if self
            .active_signatures
            .iter()
            .any(|active| std::ptr::eq(*active, signature))
        {
            return;
        }
        self.active_signatures.push(signature);
        let generics = program.state_signature_type_parameters(signature);
        let parameters = program.state_signature_parameters(signature);
        let previous_mask = self.normalizer.masked.len();
        self.normalizer
            .masked
            .extend(generics.iter().map(|parameter| parameter.symbol));
        self.normalizer
            .masked
            .extend(parameters.iter().map(|parameter| parameter.symbol));
        self.normalizer.masked.extend(
            signature
                .conformance_bounds
                .iter()
                .map(|bound| bound.binder),
        );
        for generic in generics {
            use crate::source_state::data::{MachineParameterContract, TypeParameterKind};
            match &generic.kind {
                TypeParameterKind::Type | TypeParameterKind::Implementation => {}
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => self.reference(*type_reference),
                TypeParameterKind::Proof { contract } => self.signature(contract),
                TypeParameterKind::Machine { contract } => match contract {
                    MachineParameterContract::Structural(nested) => self.signature(nested),
                    MachineParameterContract::Nominal {
                        instantiated: Some(nested),
                        ..
                    } => self.signature(nested),
                    MachineParameterContract::Nominal {
                        receiving_arguments,
                        trait_arguments,
                        ..
                    } => {
                        for argument in receiving_arguments.iter().chain(trait_arguments) {
                            self.reference(*argument);
                        }
                    }
                    MachineParameterContract::RequirementIdentity => {}
                },
                TypeParameterKind::Proposition { contract } => {
                    let formals = program.state_parameters.span_or_empty(contract.parameters);
                    let previous = self.normalizer.masked.len();
                    self.normalizer
                        .masked
                        .extend(formals.iter().map(|formal| formal.symbol));
                    for formal in formals {
                        self.reference(formal.type_reference);
                    }
                    self.normalizer.masked.truncate(previous);
                }
            }
        }
        for parameter in parameters {
            self.reference(parameter.type_reference);
        }
        self.reference(signature.return_type);
        self.normalizer.masked.truncate(previous_mask);
        self.active_signatures.pop();
    }
}

impl Extend<SymbolHandle> for OperandOccurrences<'_, '_> {
    fn extend<Symbols: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: Symbols) {
        for symbol in symbols {
            self.normalizer.canonical_index(symbol);
        }
    }
}

impl crate::source_state::references::TypedReferences for OperandOccurrences<'_, '_> {
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn callable_contract(
        &mut self,
        _: crate::source_state::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        false
    }
    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        self.reference(reference);
        false
    }
    fn expression(
        &mut self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        if self.active_expressions.contains(&expression) {
            return false;
        }
        self.active_expressions.push(expression);
        true
    }
    fn leave_expression(&mut self, _: crate::source_state::expression::ExpressionHandle) {
        self.active_expressions.pop();
    }
}

pub(crate) struct TypeParameterNormalizer {
    declared: Vec<SymbolHandle>,
    canonical: Vec<(SymbolHandle, usize)>,
    masked: Vec<SymbolHandle>,
}

impl TypeParameterNormalizer {
    pub(crate) fn new(declared: Vec<SymbolHandle>) -> Self {
        Self {
            declared,
            canonical: Vec::new(),
            masked: Vec::new(),
        }
    }

    fn canonical_index(&mut self, symbol: SymbolHandle) -> Option<usize> {
        if self.declared.is_empty()
            || self.masked.contains(&symbol)
            || !self.declared.contains(&symbol)
        {
            return None;
        }
        if let Some((_, index)) = self
            .canonical
            .iter()
            .find(|(candidate, _)| *candidate == symbol)
        {
            return Some(*index);
        }
        let index = self.canonical.len();
        self.canonical.push((symbol, index));
        Some(index)
    }

    pub(crate) fn bindings(&self) -> Vec<(SymbolHandle, String)> {
        if self.canonical.is_empty() {
            return Vec::new();
        }
        let mut bindings = Vec::with_capacity(self.canonical.len());
        for &(symbol, index) in &self.canonical {
            bindings.push((symbol, format!("${index}")));
        }
        bindings
    }
}
