use crate::source_state::data::TypeParameterKind;
use crate::source_state::types::TypeReferenceHandle;
use symbols::SymbolHandle;

pub struct SourceTypeCursor {
    current: TypeReferenceHandle,
    substitutions: Vec<(SymbolHandle, TypeReferenceHandle)>,
}
impl SourceTypeCursor {
    pub fn new(current: TypeReferenceHandle) -> Self {
        Self {
            current,
            substitutions: Vec::new(),
        }
    }
    pub fn current(&mut self, program: &crate::source_state::TypedTrees) -> TypeReferenceHandle {
        self.current = substituted_type_reference(program, self.current, &self.substitutions);
        self.current
    }
    pub fn field(
        &mut self,
        program: &crate::source_state::TypedTrees,
        symbol: SymbolHandle,
    ) -> Option<TypeReferenceHandle> {
        self.current =
            field_type_reference(program, self.current, symbol, &mut self.substitutions)?;
        Some(self.current(program))
    }
    pub fn element(
        &mut self,
        program: &crate::source_state::TypedTrees,
    ) -> Option<TypeReferenceHandle> {
        self.current = indexed_element_type_reference(program, self.current, &self.substitutions)?;
        Some(self.current(program))
    }
}

fn attached_data_field_type_reference(
    program: &crate::source_state::TypedTrees,
    machine: &crate::source_state::machine::Machine,
    symbol: SymbolHandle,
) -> Option<TypeReferenceHandle> {
    if machine.attached_data_application.is_valid() {
        return SourceTypeCursor::new(machine.attached_data_application).field(program, symbol);
    }
    let data = program.unique_data_definition_by_symbol(machine.attached_data_symbol)?;
    data_field_type_reference(program, data, symbol)
}
pub fn field_type_reference(
    program: &crate::source_state::TypedTrees,
    type_reference: crate::source_state::types::TypeReferenceHandle,
    field_symbol: SymbolHandle,
    substitutions: &mut Vec<(
        SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )>,
) -> Option<crate::source_state::types::TypeReferenceHandle> {
    let type_reference = substituted_type_reference(program, type_reference, substitutions);
    match program.type_reference_table.type_reference(type_reference) {
        crate::source_state::types::TypeReferenceNode::Reference { referee, .. }
        | crate::source_state::types::TypeReferenceNode::Constrained {
            base_type: referee, ..
        } => field_type_reference(program, *referee, field_symbol, substitutions),
        crate::source_state::types::TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            ..
        } => {
            if let Some(instance) = program
                .data_application_definition(type_reference)
                .filter(|_| {
                    substitutions.is_empty()
                        || program.normalized_type_identity(type_reference)
                            == program.type_identity(
                                crate::source_state::type_identity::TypeIdentityRequest {
                                    substitutions,
                                    ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(
                                        type_reference,
                                    )
                                },
                            )
                })
                .or_else(|| program.closed_data_definition(type_reference))
            {
                return data_field_type_reference(program, instance, field_symbol);
            }
            let data = program.unique_data_definition_by_symbol(*base_symbol)?;
            let params_and_args = program
                .data_type_parameters(data)
                .iter()
                .zip(
                    program
                        .type_reference_table
                        .type_reference_handles(*arguments),
                )
                .filter(|&(parameter, _argument)| {
                    matches!(parameter.kind, TypeParameterKind::Type)
                });
            if substitutions.is_empty() {
                substitutions.extend(
                    params_and_args.map(|(parameter, argument)| (parameter.symbol, *argument)),
                );
            } else {
                let bindings: Vec<_> = params_and_args
                    .map(|(parameter, argument)| {
                        (
                            parameter.symbol,
                            substituted_type_reference(program, *argument, substitutions),
                        )
                    })
                    .collect();
                substitutions.extend(bindings);
            }
            data_field_type_reference(program, data, field_symbol)
        }
        crate::source_state::types::TypeReferenceNode::Named {
            symbol: base_symbol,
            ..
        } => {
            if let Some(machine) = program.machine(*base_symbol) {
                attached_data_field_type_reference(program, machine, field_symbol)
            } else {
                program
                    .unique_data_definition_by_symbol(*base_symbol)
                    .and_then(|data| data_field_type_reference(program, data, field_symbol))
            }
        }
        crate::source_state::types::TypeReferenceNode::Callable { .. }
        | crate::source_state::types::TypeReferenceNode::ConstExpression(_)
        | crate::source_state::types::TypeReferenceNode::FixedArray { .. }
        | crate::source_state::types::TypeReferenceNode::Slice { .. }
        | crate::source_state::types::TypeReferenceNode::Unit => None,
    }
}

pub fn indexed_element_type_reference(
    program: &crate::source_state::TypedTrees,
    type_reference: crate::source_state::types::TypeReferenceHandle,
    substitutions: &[(
        SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )],
) -> Option<crate::source_state::types::TypeReferenceHandle> {
    let type_reference = substituted_type_reference(program, type_reference, substitutions);
    let element = match program.type_reference_table.type_reference(type_reference) {
        crate::source_state::types::TypeReferenceNode::Reference { referee, .. }
        | crate::source_state::types::TypeReferenceNode::Constrained {
            base_type: referee, ..
        } => indexed_element_type_reference(program, *referee, substitutions),
        crate::source_state::types::TypeReferenceNode::FixedArray { element_type, .. }
        | crate::source_state::types::TypeReferenceNode::Slice { element_type } => {
            Some(*element_type)
        }
        crate::source_state::types::TypeReferenceNode::Callable { .. }
        | crate::source_state::types::TypeReferenceNode::ConstExpression(_)
        | crate::source_state::types::TypeReferenceNode::Generic { .. }
        | crate::source_state::types::TypeReferenceNode::Named { .. }
        | crate::source_state::types::TypeReferenceNode::Unit => None,
    }?;
    let collection_policy = program
        .type_reference_table
        .arithmetic_domain(type_reference);
    if collection_policy != numerics::arithmetic::ArithmeticDomain::Exact
        && program.type_reference_table.arithmetic_domain(element)
            == numerics::arithmetic::ArithmeticDomain::Exact
        && program
            .type_reference_table
            .element_inherits_collection_arithmetic_policy(element, &program.symbols)
    {
        program
            .type_reference_table
            .find_policy_qualified_type_reference(element, collection_policy)
    } else {
        Some(element)
    }
}

pub fn substituted_type_reference(
    program: &crate::source_state::TypedTrees,
    mut type_reference: crate::source_state::types::TypeReferenceHandle,
    substitutions: &[(
        SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )],
) -> crate::source_state::types::TypeReferenceHandle {
    if substitutions.is_empty() {
        return type_reference;
    }
    let mut remaining = substitutions.len().saturating_add(1);
    while remaining > 0 {
        remaining -= 1;
        let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } =
            program.type_reference_table.type_reference(type_reference)
        else {
            break;
        };
        let Some(replacement) = substitutions
            .iter()
            .rev()
            .find_map(|(parameter, replacement)| (*parameter == *symbol).then_some(*replacement))
        else {
            break;
        };
        if replacement == type_reference {
            break;
        }
        type_reference = replacement;
    }
    type_reference
}

fn data_field_type_reference(
    program: &crate::source_state::TypedTrees,
    data: &crate::source_state::data::DataDefinition,
    field_symbol: SymbolHandle,
) -> Option<crate::source_state::types::TypeReferenceHandle> {
    if !field_symbol.is_valid() {
        return None;
    }

    program
        .data_members(data)
        .iter()
        .find_map(|member| match member {
            crate::source_state::data::DataMember::Field(field) => {
                (field.symbol == field_symbol).then_some(field.type_reference)
            }
            crate::source_state::data::DataMember::Variant(variant) => program
                .data_payload_fields(variant)
                .iter()
                .find_map(|field| (field.symbol == field_symbol).then_some(field.type_reference)),
        })
}
