use crate::source_state::TypedTrees;
use crate::source_state::expression::BinaryOperator;
use crate::source_state::operator::OperatorDefinition;
use crate::source_state::signature::StateParameter;
use crate::source_state::types::PrimitiveType;
use crate::source_state::types::TypeReferenceHandle;
use numerics::intrinsics::NumericIntrinsic;
use numerics::intrinsics::NumericResult;
use numerics::intrinsics::NumericType;
use numerics::intrinsics::PrimitiveFloatBinaryOperation;
use numerics::intrinsics::PrimitiveIntegerComparisonOperation;

pub const fn primitive_numeric_type(primitive: PrimitiveType) -> Option<NumericType> {
    Some(match primitive {
        PrimitiveType::Integer(carrier) => NumericType::Integer(carrier),
        PrimitiveType::F32 => NumericType::F32,
        PrimitiveType::F64 => NumericType::F64,
        PrimitiveType::Bool
        | PrimitiveType::Addr
        | PrimitiveType::Selector
        | PrimitiveType::UnboundedInteger(_) => return None,
    })
}

impl TypedTrees {
    /// A value cast that changes a floating-point carrier selects the exact
    /// Core conversion for its declared operand and destination.
    pub fn cast_numeric_conversion(
        &self,
        cast: &crate::source_state::expression::TableCastExpression,
    ) -> Option<NumericIntrinsic> {
        if cast.form != language_core::CastForm::Value || !cast.semantic_domain.is_empty() {
            return None;
        }
        let carrier = |reference| {
            if !self.type_reference_table.contains_type_reference(reference) {
                return None;
            }
            self.primitive_type_reference(reference)
                .and_then(primitive_numeric_type)
        };
        let source = carrier(cast.operand_type)?;
        let target = carrier(cast.target_type)?;
        (source != target && (source.is_float() || target.is_float())).then_some(
            NumericIntrinsic::Conversion {
                source,
                target,
                domain: numerics::arithmetic::ArithmeticDomain::Exact,
            },
        )
    }

    pub fn numeric_intrinsic_execution(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<NumericIntrinsic> {
        if !symbol.is_valid() {
            return None;
        }
        let operator = self.operator_definition_by_symbol(symbol);
        if operator.is_some_and(|operator| !operator.is_boundary) {
            return None;
        }
        let machine = self.machine(symbol).or_else(|| {
            self.machine_by_entry_state_symbol(symbol)
                .map(|(machine, _)| machine)
        });
        if let Some(machine) = machine {
            if machine.supply_mode != source_declarations::MachineSupplyMode::TopLevelRequirement
                || machine.body_is_present
                || !self.machine_type_parameters(machine).is_empty()
            {
                return None;
            }
            let [entry] = self.machine_states(machine).as_array()?;
            let (namespace, name) = machine.name.as_str().rsplit_once("::")?;
            if namespace.is_empty() || name.is_empty() || namespace.contains("::") {
                return None;
            }
            return self.numeric_requirement_execution(
                namespace,
                name,
                self.state_parameters(entry),
                entry.return_type,
                self.machine_token_binding_by_symbol(machine.symbol),
            );
        }
        let operator = operator?;
        let [namespace, name] = self.operator_path_members(operator.name).as_array()?;
        self.numeric_requirement_execution(
            namespace.as_str(),
            name.as_str(),
            self.operator_parameters(operator),
            operator.return_type,
            Some(operator),
        )
    }

    fn numeric_requirement_execution(
        &self,
        namespace: &str,
        name: &str,
        parameters: arena::RootRows<'_, StateParameter>,
        return_type: TypeReferenceHandle,
        operator: Option<&OperatorDefinition>,
    ) -> Option<NumericIntrinsic> {
        if let Some(execution) =
            operator.and_then(|operator| self.numeric_token_execution(operator))
        {
            return Some(execution);
        }
        let intrinsic = crate::source_state::numeric_declarations::resolve(
            namespace,
            name,
            self.return_arithmetic_domain(return_type),
        )?;
        let result = match self.primitive_type_reference(return_type) {
            Some(PrimitiveType::Bool) => Some(NumericResult::Boolean),
            Some(primitive) => primitive_numeric_type(primitive).map(NumericResult::Primitive),
            None => (self.core_vocabulary(self.type_reference_symbol(return_type))
                == Some(language_core::core_vocabulary::CoreVocabulary::FloatClass))
            .then_some(NumericResult::FloatClass),
        };
        intrinsic
            .accepts(
                parameters.iter().map(|parameter| {
                    self.primitive_type_reference(parameter.type_reference)
                        .and_then(primitive_numeric_type)
                }),
                result,
            )
            .then_some(intrinsic.execution)
    }

    fn return_arithmetic_domain(
        &self,
        return_type: TypeReferenceHandle,
    ) -> numerics::arithmetic::ArithmeticDomain {
        use numerics::arithmetic::ArithmeticDomain;
        let legacy = self.type_reference_table.arithmetic_domain(return_type);
        if legacy != ArithmeticDomain::Exact {
            return legacy;
        }
        let crate::source_state::types::TypeReferenceNode::Constrained { constraints, .. } =
            self.type_reference_table.type_reference(return_type)
        else {
            return ArithmeticDomain::Exact;
        };
        let Some(nodes) = self.type_reference_table.constraint_span(*constraints) else {
            return ArithmeticDomain::Exact;
        };
        let mut policy = ArithmeticDomain::Exact;
        for node in nodes {
            let crate::source_state::types::TypeConstraintNode::Domain(domain) = node else {
                continue;
            };
            if domain.subject != crate::source_state::types::DomainConstraintSubject::Declared {
                continue;
            }
            let found = match self.core_vocabulary(domain.symbol) {
                Some(language_core::core_vocabulary::CoreVocabulary::WrappingPolicy) => {
                    ArithmeticDomain::Wrapping
                }
                Some(language_core::core_vocabulary::CoreVocabulary::SaturatingPolicy) => {
                    ArithmeticDomain::Saturating
                }
                Some(language_core::core_vocabulary::CoreVocabulary::TrappingPolicy) => {
                    ArithmeticDomain::Trapping
                }
                _ => continue,
            };
            if policy != ArithmeticDomain::Exact && policy != found {
                return ArithmeticDomain::Exact;
            }
            policy = found;
        }
        policy
    }

    fn numeric_token_execution(&self, operator: &OperatorDefinition) -> Option<NumericIntrinsic> {
        if let Some((operation, format)) =
            crate::source_state::operator::primitive_float_binary_semantics(self, operator)
        {
            use PrimitiveFloatBinaryOperation as Operation;
            let operation = match operation {
                BinaryOperator::Add => Operation::Add,
                BinaryOperator::Subtract => Operation::Subtract,
                BinaryOperator::Multiply => Operation::Multiply,
                BinaryOperator::Divide => Operation::Divide,
                BinaryOperator::Equal => Operation::Equal,
                BinaryOperator::NotEqual => Operation::NotEqual,
                BinaryOperator::Less => Operation::Less,
                BinaryOperator::LessOrEqual => Operation::LessOrEqual,
                BinaryOperator::Greater => Operation::Greater,
                BinaryOperator::GreaterOrEqual => Operation::GreaterOrEqual,
                _ => return None,
            };
            return Some(NumericIntrinsic::FloatBinary { operation, format });
        }
        use PrimitiveIntegerComparisonOperation as Comparison;
        use language_core::operator_spelling::OperatorSpelling;
        let operation = match operator.spelling {
            Some(OperatorSpelling::Equal) => Comparison::Equal,
            Some(OperatorSpelling::NotEqual) => Comparison::NotEqual,
            Some(OperatorSpelling::Less) => Comparison::Less,
            Some(OperatorSpelling::LessEqual) => Comparison::LessOrEqual,
            Some(OperatorSpelling::Greater) => Comparison::Greater,
            Some(OperatorSpelling::GreaterEqual) => Comparison::GreaterOrEqual,
            _ => return None,
        };
        let [left, right] = self.operator_parameters(operator).as_array()?;
        let primitive = self.primitive_type_reference(left.type_reference)?;
        if self.primitive_type_reference(right.type_reference) != Some(primitive)
            || self.primitive_type_reference(operator.return_type) != Some(PrimitiveType::Bool)
        {
            return None;
        }
        let integer_type = primitive_numeric_type(primitive)?;
        (!integer_type.is_float()).then_some(NumericIntrinsic::IntegerComparison {
            operation,
            integer_type,
        })
    }
}
