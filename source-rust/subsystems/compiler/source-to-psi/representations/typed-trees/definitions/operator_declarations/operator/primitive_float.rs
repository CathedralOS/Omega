use crate::source_state::{TypedTrees, expression::BinaryOperator};

const fn operation_returns_boolean(operation: BinaryOperator) -> bool {
    matches!(
        operation,
        BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
    )
}

const fn operation_spelling(
    operation: BinaryOperator,
) -> Option<language_core::operator_spelling::OperatorSpelling> {
    use language_core::operator_spelling::OperatorSpelling;

    Some(match operation {
        BinaryOperator::Add => OperatorSpelling::Add,
        BinaryOperator::Subtract => OperatorSpelling::Subtract,
        BinaryOperator::Multiply => OperatorSpelling::Multiply,
        BinaryOperator::Divide => OperatorSpelling::Divide,
        _ => return super::spellings::comparison_operator_spelling(operation),
    })
}

pub fn primitive_float_binary_semantics(
    typed: &TypedTrees,
    operator: &super::OperatorDefinition,
) -> Option<(BinaryOperator, numeric_literals::FloatFormat)> {
    operator.spelling?;
    let [namespace, requirement] = typed.operator_path_members(operator.name).as_array()?;
    if namespace.as_str() != "Float" {
        return None;
    }
    let operation = match requirement.as_str() {
        "add" => BinaryOperator::Add,
        "subtract" => BinaryOperator::Subtract,
        "multiply" => BinaryOperator::Multiply,
        "divide" => BinaryOperator::Divide,
        "equal" => BinaryOperator::Equal,
        "not_equal" => BinaryOperator::NotEqual,
        "less" => BinaryOperator::Less,
        "less_or_equal" => BinaryOperator::LessOrEqual,
        "greater" => BinaryOperator::Greater,
        "greater_or_equal" => BinaryOperator::GreaterOrEqual,
        _ => return None,
    };
    if operator.spelling != operation_spelling(operation) {
        return None;
    }
    let [left, right] = typed.operator_parameters(operator).as_array()?;
    let primitive = typed.primitive_type_reference(left.type_reference)?;
    if typed.primitive_type_reference(right.type_reference) != Some(primitive) {
        return None;
    }
    let format = match primitive {
        crate::source_state::types::PrimitiveType::F32 => numeric_literals::FloatFormat::F32,
        crate::source_state::types::PrimitiveType::F64 => numeric_literals::FloatFormat::F64,
        _ => return None,
    };
    let expected_result = if operation_returns_boolean(operation) {
        crate::source_state::types::PrimitiveType::Bool
    } else {
        primitive
    };
    if typed.primitive_type_reference(operator.return_type) != Some(expected_result) {
        return None;
    }
    Some((operation, format))
}

pub fn is_sealed_toolchain_float_operator(
    typed: &TypedTrees,
    operator: &super::OperatorDefinition,
) -> bool {
    let Some([namespace, name]) = typed.operator_path_members(operator.name).as_array() else {
        return false;
    };
    // Custody comes from the exact authored catalog declaration.
    // A semantic declaration identity also contains its overload
    // signature, so a path-only comparison cannot authenticate it.
    if typed.symbols.core_source(operator.symbol)
        != Some(language_core::core_vocabulary::CoreSource::FloatOperations)
    {
        return false;
    }
    let display_path = typed.symbols.display_path(operator.symbol, "::");
    display_path
        .strip_prefix(namespace.as_str())
        .and_then(|rest| rest.strip_prefix("::"))
        == Some(name.as_str())
        && typed
            .symbols
            .sealed_declaration(operator.symbol, &display_path)
            == Some(language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement)
}

#[cfg(test)]
#[test]
fn default_float_spelling_uses_exact_catalog_custody_not_a_bare_nominal_path() {
    use crate::source_inputs::SourceMap;
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_state::{machine::Machine, signature::StateParameter, state::State};
    use crate::source_symbols::SymbolTableBuilder;
    use language_core::operator_spelling::OperatorSpelling;
    use source_admission::SourceOrigin;
    use source_text::{SourceSpan, Span};
    use std::{path::PathBuf, sync::Arc};
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    let (file, bytes) = bundled_declarations::sealed_intrinsics::float_operations_source();
    let original = std::str::from_utf8(bytes).unwrap();
    for (origin, edited, accepted) in [
        (SourceOrigin::Toolchain, false, true),
        (SourceOrigin::User, false, false),
        (SourceOrigin::Toolchain, true, false),
    ] {
        let text = if edited {
            format!("{original}\n// changed catalog")
        } else {
            original.to_owned()
        };
        let mut sources = SourceMap::default();
        let id = sources
            .add_with_metadata(
                PathBuf::from("/compiler/core").join(file),
                text.clone(),
                PathBuf::from("/compiler/core"),
                None,
                origin,
            )
            .source_id;
        let start = text.find("Float::divide(").unwrap();
        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([(
                    SymbolKind::Machine,
                    SymbolNameRef::Source(SourceSpan::new(
                        id,
                        Span::new(start, start + "Float::divide".len()),
                    )),
                )]),
        );
        let symbol = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
        let float_symbol = children.handle_at(BuiltinTypeAtom::F32.ordinal() as u32);
        let entry = builder
            .insert_children(
                symbol,
                [(SymbolKind::State, SymbolNameRef::Static("divide"))],
            )
            .start();
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let float = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: float_symbol,
            name: "f32".into(),
        });
        let parameters = typed.state_parameters.insert_many([
            StateParameter {
                type_reference: float,
                ..Default::default()
            },
            StateParameter {
                type_reference: float,
                ..Default::default()
            },
        ]);
        let mut machine = Machine {
            symbol,
            name: "Float::divide".into(),
            ..Default::default()
        };
        typed.push_machine_state(
            &mut machine,
            State {
                symbol: entry,
                name: "divide".into(),
                parameters,
                return_type: float,
                ..Default::default()
            },
        );
        typed.push_machine(machine);
        let mut operator = super::OperatorDefinition {
            symbol,
            is_public: true,
            is_boundary: true,
            parameters,
            return_type: float,
            spelling: Some(OperatorSpelling::Divide),
            ..Default::default()
        };
        typed.push_operator_path_member(&mut operator, "Float".into());
        typed.push_operator_path_member(&mut operator, "divide".into());
        if accepted {
            assert_ne!(
                typed.normalized_hermetic_symbol_identity(symbol).unwrap(),
                "toolchain::Float::divide"
            );
        }
        assert_eq!(is_default_primitive_operator(&typed, &operator), accepted);
        if accepted {
            operator.spelling = Some(OperatorSpelling::Add);
            assert!(!is_default_primitive_operator(&typed, &operator));
            operator.spelling = Some(OperatorSpelling::Divide);
            operator.name = Default::default();
            typed.push_operator_path_member(&mut operator, "Float".into());
            typed.push_operator_path_member(&mut operator, "add".into());
            assert!(!is_sealed_toolchain_float_operator(&typed, &operator));
            operator.symbol =
                symbols::SymbolHandle::from_parts(symbol.arena_index(), symbol.generation() + 1);
            assert!(!is_sealed_toolchain_float_operator(&typed, &operator));
        }
    }
}

pub(crate) fn is_default_primitive_operator(
    typed: &TypedTrees,
    operator: &super::OperatorDefinition,
) -> bool {
    operator.is_boundary
        && operator.is_public
        && !operator.home_domain.is_valid()
        && is_sealed_toolchain_float_operator(typed, operator)
        && primitive_float_binary_semantics(typed, operator).is_some()
}
