// Reviews public constants and open fixed-array type aliases, preserving extent expressions and declaration coordinates until const arguments are supplied.
use super::{callables::declared_type, declarations::unavailable};
use application_identity::type_identity::{
    compiler_type_atom, compiler_type_identity,
    encoding::{atom, byte_atom, compound},
    vocabulary::{ArrayLengthForm, IndexForm, Label, NameForm, OwnerForm, TypeForm},
};
use diagnostics::Diagnostic;
use review_evidence::record::*;
use source_compiler::{
    compile_product::PackageDeclarations, representations::source_inputs::SourceMap,
};
use syntax_trees::{
    expression::{BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator},
    item::{ConstDefinition, Item, TypeAliasDefinition, TypeParameter, TypeParameterKind},
    types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode},
};

fn is_boolean_storage(spelling: &str) -> bool {
    spelling
        .strip_prefix("bool")
        .and_then(numerics::integer_carrier::positive_decimal_width)
        .and_then(|width| semantic_vocabulary::BooleanWidth::new(width.get()))
        .is_some()
}

fn fixed_integer_type(canonical: &str) -> Option<numeric_literals::LandedIntegerType> {
    use numeric_literals::LandedIntegerType;
    const NAMES: &[&str] = &[
        "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128",
    ];
    NAMES
        .iter()
        .find(|&&name| canonical == compiler_type_identity(name))
        .and_then(|&name| LandedIntegerType::from_name(name))
}

fn float_format_for_canonical(canonical: &str) -> Option<numeric_literals::FloatFormat> {
    use numeric_literals::FloatFormat;
    if canonical == compiler_type_identity("f32") {
        Some(FloatFormat::F32)
    } else if canonical == compiler_type_identity("f64") {
        Some(FloatFormat::F64)
    } else {
        None
    }
}

fn format_float_bits(format: numeric_literals::FloatFormat, bits: u64) -> String {
    match format {
        numeric_literals::FloatFormat::F32 => format!("f32:0x{:08x}", bits as u32),
        numeric_literals::FloatFormat::F64 => format!("f64:0x{bits:016x}"),
    }
}

pub(super) fn layout_query_operand(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner_path: Option<&str>,
    owner_parameters: &[TypeParameter],
    local_parameters: &[TypeParameter],
    call: &syntax_trees::expression::TableCallExpression,
) -> Result<PackageReviewTypeIdentity, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let incomplete = || unavailable("the layout query operand");
    let static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
        if !call.machine_arguments.is_empty() {
            call.machine_arguments.as_ref()
        } else if call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(application),
                ..
            } = ast.expressions.expression(call.callee)
        {
            application.arguments.as_ref()
        } else {
            &[]
        };
    let [type_arg] = static_arguments else {
        return Err(incomplete());
    };
    if type_arg.type_reference.is_valid() {
        let canonical = if let Some(owner) = owner_path
            && (!owner_parameters.is_empty() || !local_parameters.is_empty())
        {
            let mut combined = Vec::with_capacity(owner_parameters.len() + local_parameters.len());
            combined.extend_from_slice(owner_parameters);
            combined.extend_from_slice(local_parameters);
            open_type(
                declarations,
                files,
                &combined,
                owner,
                type_arg.type_reference,
                0,
            )?
        } else {
            declared_type(declarations, files, type_arg.type_reference, owner_path)?
        };
        return Ok(PackageReviewTypeIdentity { canonical });
    }
    if type_arg.application.is_some() || type_arg.const_literal.is_some() {
        return Err(incomplete());
    }
    let last = type_arg.path.last().ok_or_else(incomplete)?;
    let spelling = last.as_str(ast);
    if type_arg.path.len() == 1 {
        if let Some(position) = owner_parameters.iter().position(|parameter| {
            matches!(parameter.kind, TypeParameterKind::Type)
                && parameter.name.as_str(ast) == spelling
        }) {
            return Ok(PackageReviewTypeIdentity {
                canonical: compound(
                    TypeForm::Named,
                    [atom(Label::Name, &format!("type-parameter:{position}"))],
                ),
            });
        }
        if let Some(position) = local_parameters.iter().position(|parameter| {
            matches!(parameter.kind, TypeParameterKind::Type)
                && parameter.name.as_str(ast) == spelling
        }) {
            let ordinal = owner_parameters.len() + position;
            return Ok(PackageReviewTypeIdentity {
                canonical: compound(
                    TypeForm::Named,
                    [atom(Label::Name, &format!("type-parameter:{ordinal}"))],
                ),
            });
        }
    }
    if type_arg.path.len() == 1
        && (is_boolean_storage(spelling)
            || matches!(
                spelling,
                "f32"
                    | "f64"
                    | "address"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "i128"
                    | "u8"
                    | "u16"
                    | "u32"
                    | "u64"
                    | "u128"
            ))
    {
        return Ok(PackageReviewTypeIdentity {
            canonical: compiler_type_identity(spelling),
        });
    }
    let symbol = syntax
        .resolved
        .static_argument_symbol(&syntax.dense_index, type_arg)
        .or_else(|| syntax.resolved.static_machine_argument(last.source_span()))
        .ok_or_else(incomplete)?;
    let mut owners =
        ast.root_item_handles().iter().copied().filter(|&owner| {
            syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
        });
    let (Some(owner), None) = (owners.next(), owners.next()) else {
        return Err(incomplete());
    };
    let name = match ast.root_item(owner) {
        Item::Data(data) => &data.name,
        Item::Domain(domain) => &domain.name,
        Item::TypeAlias(alias) => &alias.name,
        Item::Capability(_)
        | Item::Conformance(_)
        | Item::Const(_)
        | Item::Measure(_)
        | Item::Package(_)
        | Item::Use(_)
        | Item::Machine(_)
        | Item::Trait(_) => return Err(incomplete()),
    };
    let file = files
        .file_at(name.source_span())
        .filter(|file| {
            files.source_is_selected(file.source_id)
                && (file.origin.is_toolchain() || file.package_identity.is_some())
        })
        .ok_or_else(incomplete)?;
    let path = format!(
        "{}::{}",
        file.logical_filename().map_err(unavailable)?,
        name.as_str(ast)
    );
    let identity = super::declarations::nominal_identity_from_parts(
        file,
        &path,
        files.toolchain_source_identities().map_err(unavailable)?,
    )?;
    let owner_atom = match &identity.owner {
        PackageReviewNominalOwner::Package(package) => {
            byte_atom(OwnerForm::Package, &package.digest())
        }
        PackageReviewNominalOwner::ToolchainSource(source) => {
            byte_atom(OwnerForm::ToolchainSource, &source.digest)
        }
        PackageReviewNominalOwner::Unresolved => return Err(incomplete()),
    };
    let nominal = compound(
        NameForm::Nominal,
        [owner_atom, atom(Label::Path, &identity.path)],
    );
    Ok(PackageReviewTypeIdentity {
        canonical: compound(TypeForm::Named, [atom(Label::Name, &nominal)]),
    })
}

pub(super) fn target_dependent_const_expression(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner_path: &str,
    handle: ExpressionHandle,
    depth: usize,
) -> Result<PackageReviewContractExpression, Vec<Diagnostic>> {
    use language_core::data_layout_queries::DataLayoutQueryKind;
    if depth > 16 {
        return Err(unavailable("the evaluated constant"));
    }
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    match ast.expressions.expression(handle) {
        ExpressionNode::Integer(literal) => {
            let number = literal
                .value_bignum()
                .ok_or_else(|| unavailable("a checked constant integer"))?;
            Ok(PackageReviewContractExpression::Integer(number.to_string()))
        }
        ExpressionNode::Boolean(value) => Ok(PackageReviewContractExpression::Boolean(*value)),
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::BitwiseNot => {
            let operand = target_dependent_const_expression(
                declarations,
                files,
                owner_path,
                unary.operand,
                depth + 1,
            )?;
            Ok(PackageReviewContractExpression::Unary {
                operator: PackageReviewContractUnaryOperator::BitwiseNot,
                operand: Box::new(operand),
            })
        }
        ExpressionNode::Binary(binary) => {
            if binary.negation
                || binary.policy != numerics::arithmetic::ArithmeticDomain::Exact
                || syntax
                    .resolved
                    .call_route_for_expression(&syntax.dense_index, handle)
                    .is_some()
            {
                return Err(unavailable("the evaluated constant"));
            }
            use PackageReviewContractBinaryOperator as Op;
            let operator = match binary.operator {
                BinaryOperator::Add => Op::Add,
                BinaryOperator::Subtract => Op::Subtract,
                BinaryOperator::Multiply => Op::Multiply,
                BinaryOperator::Divide => Op::Divide,
                BinaryOperator::Modulo => Op::Modulo,
                BinaryOperator::BitwiseAnd => Op::BitwiseAnd,
                BinaryOperator::BitwiseOr => Op::BitwiseOr,
                BinaryOperator::BitwiseXor => Op::BitwiseXor,
                BinaryOperator::ShiftLeft => Op::ShiftLeft,
                BinaryOperator::ShiftRight => Op::ShiftRight,
                BinaryOperator::And
                | BinaryOperator::Equal
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::NotEqual
                | BinaryOperator::Or => return Err(unavailable("the evaluated constant")),
            };
            let left = target_dependent_const_expression(
                declarations,
                files,
                owner_path,
                binary.left,
                depth + 1,
            )?;
            let right = target_dependent_const_expression(
                declarations,
                files,
                owner_path,
                binary.right,
                depth + 1,
            )?;
            Ok(PackageReviewContractExpression::Binary {
                meaning: PackageReviewContractOperatorMeaning::Builtin,
                operator,
                left: Box::new(left),
                right: Box::new(right),
            })
        }
        ExpressionNode::Name {
            application: None, ..
        } => {
            let symbol = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, handle)
                .ok_or_else(|| unavailable("the evaluated constant"))?;
            let mut owners = ast.root_item_handles().iter().copied().filter(|&owner| {
                syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
            });
            let (Some(owner), None) = (owners.next(), owners.next()) else {
                return Err(unavailable("the evaluated constant"));
            };
            let Item::Const(referenced) = ast.root_item(owner) else {
                return Err(unavailable("the evaluated constant"));
            };
            let file = files
                .file_at(referenced.declaration.name.source_span())
                .filter(|file| {
                    files.source_is_selected(file.source_id)
                        && (file.origin.is_toolchain() || file.package_identity.is_some())
                })
                .ok_or_else(|| unavailable("the evaluated constant"))?;
            let path = format!(
                "{}::{}",
                file.logical_filename().map_err(unavailable)?,
                referenced.declaration.name.as_str(ast)
            );
            let const_identity = super::declarations::nominal_identity_from_parts(
                file,
                &path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            Ok(PackageReviewContractExpression::Nominal(const_identity))
        }
        ExpressionNode::Call(call) => {
            if let Some(query) = declarations.data_layout_query(handle) {
                if call.receiver.is_valid()
                    || !call.lifetime_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                    || !ast
                        .expressions
                        .expression_handles(call.arguments)
                        .is_empty()
                {
                    return Err(unavailable("the evaluated constant"));
                }
                let operand =
                    layout_query_operand(declarations, files, Some(owner_path), &[], &[], call)
                        .map_err(|_| unavailable("the evaluated constant"))?;
                let kind = match query {
                    DataLayoutQueryKind::Size => PackageReviewLayoutQueryKind::Size,
                    DataLayoutQueryKind::Alignment => PackageReviewLayoutQueryKind::Alignment,
                };
                return Ok(PackageReviewContractExpression::LayoutQuery { kind, operand });
            }
            if call.receiver.is_valid()
                || !call.lifetime_arguments.is_empty()
                || !call.machine_arguments.is_empty()
                || !call.evidence_arguments.is_empty()
                || !ast
                    .expressions
                    .expression_handles(call.arguments)
                    .is_empty()
            {
                return Err(unavailable("the evaluated constant"));
            }
            let symbol = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, handle)
                .or_else(|| {
                    syntax
                        .resolved
                        .expression_symbol(&syntax.dense_index, call.callee)
                })
                .ok_or_else(|| unavailable("the evaluated constant"))?;
            let mut owners = ast.root_item_handles().iter().copied().filter(|&owner| {
                syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
            });
            let (Some(owner), None) = (owners.next(), owners.next()) else {
                return Err(unavailable("the evaluated constant"));
            };
            let Item::Machine(callee) = ast.root_item(owner) else {
                return Err(unavailable("the evaluated constant"));
            };
            if callee.bodyless
                || callee.boundary
                || !callee.type_parameters.is_empty()
                || !callee.lifetime_parameters.is_empty()
            {
                return Err(unavailable("the evaluated constant"));
            }
            let file = files
                .file_at(callee.name.source_span())
                .filter(|file| {
                    files.source_is_selected(file.source_id)
                        && !file.origin.is_toolchain()
                        && file.package_identity.is_some()
                })
                .ok_or_else(|| unavailable("the evaluated constant"))?;
            let path = format!(
                "{}::{}",
                file.logical_filename().map_err(unavailable)?,
                callee.name.as_str(ast)
            );
            let callee_identity = super::declarations::nominal_identity_from_parts(
                file,
                &path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            Ok(PackageReviewContractExpression::Call {
                receiver: None,
                target: PackageReviewContractCallTarget::Nominal(callee_identity),
                static_arguments: Vec::new(),
                evidence_arguments: Vec::new(),
                arguments: Vec::new(),
            })
        }
        ExpressionNode::StructLiteral(ctor_handle)
            if !ast
                .expressions
                .struct_literal(*ctor_handle)
                .zero_omitted_fields =>
        {
            let ctor = ast.expressions.struct_literal(*ctor_handle);
            use review_evidence::record::PackageReviewConstructorField;
            let symbol = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, handle)
                .ok_or_else(|| unavailable("the evaluated constant"))?;
            let mut owners = ast.root_item_handles().iter().copied().filter(|&item| {
                syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(symbol)
            });
            let (Some(item_handle), None) = (owners.next(), owners.next()) else {
                return Err(unavailable("the evaluated constant"));
            };
            let syntax_trees::item::Item::Data(data) = ast.root_item(item_handle) else {
                return Err(unavailable("the evaluated constant"));
            };
            let data_file = files
                .file_at(data.name.source_span())
                .filter(|file| files.source_is_selected(file.source_id))
                .ok_or_else(|| unavailable("the evaluated constant"))?;
            if !data.is_public && !data_file.origin.is_toolchain() {
                return Err(unavailable(format!(
                    "private declaration `{}` in the public constant `{owner_path}`",
                    data.name.as_str(ast)
                )));
            }
            let data_path = format!(
                "{}::{}",
                data_file.logical_filename().map_err(unavailable)?,
                data.name.as_str(ast)
            );
            let data_identity = super::declarations::nominal_identity_from_parts(
                data_file,
                &data_path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            let mut fields = Vec::new();
            for field_init in ast.expressions.struct_fields(ctor.fields) {
                let mut field_identity = data_identity.clone();
                field_identity.path.push_str("::");
                field_identity.path.push_str(field_init.name.as_str(ast));
                let value = target_dependent_const_expression(
                    declarations,
                    files,
                    owner_path,
                    field_init.value,
                    depth + 1,
                )?;
                fields.push(PackageReviewConstructorField {
                    field: field_identity,
                    value,
                });
            }
            fields.sort_by(|left, right| left.field.cmp(&right.field));
            Ok(PackageReviewContractExpression::Constructor {
                data: data_identity,
                case: None,
                fields,
            })
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => Err(unavailable("the evaluated constant")),
    }
}

pub(super) fn fixed_integer_admits_i128(canonical: &str, value: i128) -> bool {
    if canonical == compiler_type_identity("i8") {
        i8::try_from(value).is_ok()
    } else if canonical == compiler_type_identity("i16") {
        i16::try_from(value).is_ok()
    } else if canonical == compiler_type_identity("i32") {
        i32::try_from(value).is_ok()
    } else if canonical == compiler_type_identity("i64") {
        i64::try_from(value).is_ok()
    } else if canonical == compiler_type_identity("i128") {
        true
    } else if canonical == compiler_type_identity("u8") {
        u8::try_from(value).is_ok()
    } else if canonical == compiler_type_identity("u16") {
        u16::try_from(value).is_ok()
    } else if canonical == compiler_type_identity("u32") {
        u32::try_from(value).is_ok()
    } else if canonical == compiler_type_identity("u64") {
        u64::try_from(value).is_ok()
    } else if canonical == compiler_type_identity("u128") {
        value >= 0
    } else {
        false
    }
}

pub(super) fn evaluate_exact_integer_constant(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    public_owner: Option<&str>,
    handle: ExpressionHandle,
    depth: usize,
) -> Option<i128> {
    if depth > 32 {
        return None;
    }
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    match ast.expressions.expression(handle) {
        ExpressionNode::Integer(literal) => {
            literal.value_bignum()?.to_string().parse::<i128>().ok()
        }
        ExpressionNode::Cast(cast_handle)
            if {
                let cast = ast.expressions.cast(*cast_handle);
                cast.domain == numerics::arithmetic::ArithmeticDomain::Exact
                    && cast.semantic_domain.is_empty()
                    && cast.target_type.is_valid()
            } =>
        {
            let cast = ast.expressions.cast(*cast_handle);
            let target_canonical =
                declared_type(declarations, files, cast.target_type, public_owner).ok()?;
            let _target_integer = fixed_integer_type(&target_canonical)?;
            let inner = evaluate_exact_integer_constant(
                declarations,
                files,
                public_owner,
                cast.value,
                depth + 1,
            )?;
            fixed_integer_admits_i128(&target_canonical, inner).then_some(inner)
        }
        ExpressionNode::Binary(binary)
            if binary.policy == numerics::arithmetic::ArithmeticDomain::Exact
                && syntax
                    .resolved
                    .call_route_for_expression(&syntax.dense_index, handle)
                    .is_none() =>
        {
            let left = evaluate_exact_integer_constant(
                declarations,
                files,
                public_owner,
                binary.left,
                depth + 1,
            )?;
            let right = evaluate_exact_integer_constant(
                declarations,
                files,
                public_owner,
                binary.right,
                depth + 1,
            )?;
            match binary.operator {
                BinaryOperator::Add => left.checked_add(right),
                BinaryOperator::Subtract => left.checked_sub(right),
                BinaryOperator::Multiply => left.checked_mul(right),
                BinaryOperator::Divide => left.checked_div(right),
                BinaryOperator::Modulo => left.checked_rem(right),
                BinaryOperator::And
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
                | BinaryOperator::Equal
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::NotEqual
                | BinaryOperator::Or
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight => None,
            }
        }
        ExpressionNode::Name {
            application: None, ..
        } => {
            let symbol = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, handle)?;
            let mut owners = ast.root_item_handles().iter().copied().filter(|&owner| {
                syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
            });
            let (Some(owner), None) = (owners.next(), owners.next()) else {
                return None;
            };
            let Item::Const(referenced) = ast.root_item(owner) else {
                return None;
            };
            let referenced_canonical =
                declared_type(declarations, files, referenced.type_reference, public_owner).ok()?;
            let _referenced_integer = fixed_integer_type(&referenced_canonical)?;
            let value = evaluate_exact_integer_constant(
                declarations,
                files,
                public_owner,
                referenced.value(),
                depth + 1,
            )?;
            fixed_integer_admits_i128(&referenced_canonical, value).then_some(value)
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Call(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => None,
    }
}

pub(super) fn constant(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    identity: PackageReviewNominalIdentity,
    constant: &ConstDefinition,
) -> Result<PackageReviewConstShape, Vec<Diagnostic>> {
    let canonical = declared_type(
        declarations,
        files,
        constant.type_reference,
        Some(&identity.path),
    )?;
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let expression = ast.expressions.expression(constant.value());
    let meaning = match expression {
        ExpressionNode::Integer(literal) if fixed_integer_type(&canonical).is_some() => {
            let integer_type = fixed_integer_type(&canonical).expect("checked");
            let number = literal
                .value_bignum()
                .filter(|number| integer_type.admits(number))
                .ok_or_else(|| unavailable("a checked constant integer"))?;
            PackageReviewConstMeaning::Evaluated(number.to_string())
        }
        ExpressionNode::Boolean(value)
            if compiler_type_atom(&canonical)
                .as_deref()
                .is_some_and(is_boolean_storage) =>
        {
            PackageReviewConstMeaning::Evaluated(value.to_string())
        }
        ExpressionNode::Float(spelling) if float_format_for_canonical(&canonical).is_some() => {
            let format = float_format_for_canonical(&canonical).expect("checked");
            let literal = spelling
                .literal(ast)
                .ok_or_else(|| unavailable("the evaluated constant"))?;
            if literal.landing().is_some_and(|explicit| explicit != format) {
                return Err(unavailable("the evaluated constant"));
            }
            let bits = match format {
                numeric_literals::FloatFormat::F32 => u64::from(literal.f32_bits()),
                numeric_literals::FloatFormat::F64 => literal.value_f64().to_bits(),
            };
            PackageReviewConstMeaning::Evaluated(format_float_bits(format, bits))
        }
        ExpressionNode::Integer(literal) if float_format_for_canonical(&canonical).is_some() => {
            let format = float_format_for_canonical(&canonical).expect("checked");
            let number = literal
                .value_bignum()
                .ok_or_else(|| unavailable("the evaluated constant"))?;
            let value = number
                .to_string()
                .parse::<f64>()
                .map_err(|_| unavailable("the evaluated constant"))?;
            let bits = match format {
                numeric_literals::FloatFormat::F32 => u64::from((value as f32).to_bits()),
                numeric_literals::FloatFormat::F64 => value.to_bits(),
            };
            PackageReviewConstMeaning::Evaluated(format_float_bits(format, bits))
        }
        ExpressionNode::Call(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::Cast(_) => {
            if let Ok(target_expression) = target_dependent_const_expression(
                declarations,
                files,
                &identity.path,
                constant.value(),
                0,
            ) {
                PackageReviewConstMeaning::TargetDependent(target_expression)
            } else if fixed_integer_type(&canonical).is_some()
                && let Some(number) = evaluate_exact_integer_constant(
                    declarations,
                    files,
                    Some(&identity.path),
                    constant.value(),
                    0,
                )
                && fixed_integer_admits_i128(&canonical, number)
            {
                PackageReviewConstMeaning::Evaluated(number.to_string())
            } else {
                return Err(unavailable("the evaluated constant"));
            }
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => return Err(unavailable("the evaluated constant")),
    };
    Ok(PackageReviewConstShape {
        identity,
        declared_type: PackageReviewTypeIdentity { canonical },
        meaning,
    })
}

pub(super) fn alias(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    identity: PackageReviewNominalIdentity,
    alias: &TypeAliasDefinition,
) -> Result<PackagePolicyTypeAlias, Vec<Diagnostic>> {
    if !alias.lifetime_parameters.is_empty() || !alias.conformance_bounds.is_empty() {
        return Err(unavailable("the alias bounds"));
    }
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let parameters = ast.items.type_parameters(alias.type_parameters);
    let mut type_parameters = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let kind = match parameter.kind {
            TypeParameterKind::Type => PackagePolicyTypeParameterKind::Type,
            TypeParameterKind::Const { type_reference } => {
                let canonical =
                    declared_type(declarations, files, type_reference, Some(&identity.path))?;
                if canonical != compiler_type_identity("u64") {
                    return Err(unavailable("an unsigned extent parameter"));
                }
                PackagePolicyTypeParameterKind::Const(PackageReviewTypeIdentity { canonical })
            }
            TypeParameterKind::Implementation
            | TypeParameterKind::Value { .. }
            | TypeParameterKind::Proof { .. }
            | TypeParameterKind::Machine { .. }
            | TypeParameterKind::Proposition { .. }
            | TypeParameterKind::SomeType => return Err(unavailable("the alias parameter kind")),
        };
        type_parameters.push(PackagePolicyTypeParameter {
            kind,
            bounds: PackageReviewDataProperties {
                multiplicity: parameter.bounds.multiplicity,
            },
        });
    }
    let canonical = open_type(
        declarations,
        files,
        parameters,
        &identity.path,
        alias.expansion,
        0,
    )?;
    Ok(PackagePolicyTypeAlias {
        identity,
        lifetime_parameter_count: 0,
        type_parameters,
        conformance_bounds: Vec::new(),
        expansion: PackageReviewTypeIdentity { canonical },
    })
}

pub(super) fn open_type(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    parameters: &[TypeParameter],
    owner_path: &str,
    reference: TypeReferenceHandle,
    depth: usize,
) -> Result<String, Vec<Diagnostic>> {
    if depth > 64 {
        return Err(unavailable("a bounded open type"));
    }
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    match ast.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name) => {
            if let Some(position) = parameters.iter().position(|parameter| {
                matches!(parameter.kind, TypeParameterKind::Type)
                    && parameter.name.as_str(ast) == name.as_str(ast)
            }) {
                return Ok(compound(
                    TypeForm::Named,
                    [atom(Label::Name, &format!("type-parameter:{position}"))],
                ));
            }
            declared_type(declarations, files, reference, Some(owner_path))
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let element = open_type(
                declarations,
                files,
                parameters,
                owner_path,
                *element_type,
                depth + 1,
            )?;
            let length = match length {
                FixedArrayLength::Literal(count) => {
                    atom(ArrayLengthForm::Literal, &count.to_string())
                }
                FixedArrayLength::Expression(handle) => {
                    let TypeReferenceNode::ConstExpression(expression) =
                        ast.type_references.type_reference(*handle)
                    else {
                        return Err(unavailable("the checked array extent"));
                    };
                    let value = Extent {
                        declarations,
                        files,
                        parameters,
                    }
                    .expression(*expression, 0)?;
                    compound(ArrayLengthForm::ConstExpression, [value])
                }
                FixedArrayLength::ConstParameter(name) => {
                    let position = parameters
                        .iter()
                        .position(|parameter| parameter.name.as_str(ast) == name.as_str(ast))
                        .ok_or_else(|| unavailable("the extent binder"))?;
                    atom(
                        ArrayLengthForm::ConstParameter,
                        &format!("type-parameter:{position}"),
                    )
                }
                _ => return Err(unavailable("the checked array extent call")),
            };
            Ok(compound(TypeForm::Array, [element, length]))
        }
        TypeReferenceNode::Slice { element_type } => Ok(compound(
            TypeForm::Slice,
            [open_type(
                declarations,
                files,
                parameters,
                owner_path,
                *element_type,
                depth + 1,
            )?],
        )),
        TypeReferenceNode::Generic {
            lifetime_arguments,
            arguments,
            ..
        } if lifetime_arguments.is_empty() && !parameters.is_empty() => {
            let symbol = syntax
                .resolved
                .type_symbol(&syntax.dense_index, reference)
                .ok_or_else(|| unavailable("a resolved open generic constructor"))?;
            let mut matches = ast
                .root_item_handles()
                .iter()
                .copied()
                .filter(|&candidate| {
                    syntax.resolved.item_symbol(&syntax.dense_index, candidate) == Some(symbol)
                });
            let (Some(candidate), None) = (matches.next(), matches.next()) else {
                return Err(unavailable("one open generic constructor"));
            };
            let (target_name, is_public, target_parameters) = match ast.root_item(candidate) {
                Item::Data(data)
                    if data.generic_instance.is_none() && data.lifetime_parameters.is_empty() =>
                {
                    (
                        &data.name,
                        data.is_public,
                        ast.items.type_parameters(data.type_parameters),
                    )
                }
                Item::Trait(target)
                    if !target.is_boundary && target.lifetime_parameters.is_empty() =>
                {
                    (
                        &target.name,
                        target.is_public,
                        ast.items.type_parameters(target.type_parameters),
                    )
                }
                Item::TypeAlias(target_alias) if target_alias.lifetime_parameters.is_empty() => (
                    &target_alias.name,
                    target_alias.is_public,
                    ast.items.type_parameters(target_alias.type_parameters),
                ),
                Item::Capability(_)
                | Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_) => return Err(unavailable("the open generic constructor")),
            };
            let file = files
                .file_at(target_name.source_span())
                .filter(|file| files.source_is_selected(file.source_id))
                .ok_or_else(|| unavailable("the open generic constructor source"))?;
            let local = target_name.as_str(ast);
            if !is_public && !file.origin.is_toolchain() {
                return Err(unavailable(format!(
                    "private declaration `{local}` in the public type of `{owner_path}`"
                )));
            }
            let owner = if let Some(package) = file.package_identity {
                byte_atom(OwnerForm::Package, &package.digest())
            } else if file.origin.is_toolchain() {
                let digest = files
                    .toolchain_source_identity_digest(file.source_id)
                    .map_err(unavailable)?;
                byte_atom(OwnerForm::ToolchainSource, &digest)
            } else {
                return Err(unavailable("the open generic constructor owner"));
            };
            let path = match file.origin {
                source_admission::SourceOrigin::Toolchain
                | source_admission::SourceOrigin::ToolchainContract => local.to_owned(),
                source_admission::SourceOrigin::User
                | source_admission::SourceOrigin::ToolchainLibrary => {
                    format!("{}::{local}", file.logical_filename().map_err(unavailable)?)
                }
            };
            let nominal = compound(NameForm::Nominal, [owner, atom(Label::Path, &path)]);
            let argument_handles = ast.type_references.type_reference_handles(*arguments);
            if argument_handles.len() != target_parameters.len() {
                return Err(unavailable("the open generic argument count"));
            }
            let mut parts = Vec::with_capacity(1 + argument_handles.len());
            parts.push(atom(Label::Name, &nominal));
            for (target_parameter, &arg_handle) in target_parameters.iter().zip(argument_handles) {
                let encoded = match target_parameter.kind {
                    TypeParameterKind::Type => open_type(
                        declarations,
                        files,
                        parameters,
                        owner_path,
                        arg_handle,
                        depth + 1,
                    )?,
                    TypeParameterKind::Const { .. } => {
                        match ast.type_references.type_reference(arg_handle) {
                            TypeReferenceNode::ConstExpression(expression) => Extent {
                                declarations,
                                files,
                                parameters,
                            }
                            .expression(*expression, 0)?,
                            TypeReferenceNode::Named(name) => {
                                if let Some(position) = parameters.iter().position(|parameter| {
                                    matches!(parameter.kind, TypeParameterKind::Const { .. })
                                        && parameter.name.as_str(ast) == name.as_str(ast)
                                }) {
                                    atom(
                                        IndexForm::ConstName,
                                        &format!("type-parameter:{position}"),
                                    )
                                } else if let Some(encoded) = open_unit_variant_const_argument(
                                    declarations,
                                    files,
                                    owner_path,
                                    arg_handle,
                                )? {
                                    encoded
                                } else {
                                    declared_type(
                                        declarations,
                                        files,
                                        arg_handle,
                                        Some(owner_path),
                                    )?
                                }
                            }
                            TypeReferenceNode::Reference { .. }
                            | TypeReferenceNode::Constrained { .. }
                            | TypeReferenceNode::FixedArray { .. }
                            | TypeReferenceNode::Slice { .. }
                            | TypeReferenceNode::Generic { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => {
                                declared_type(declarations, files, arg_handle, Some(owner_path))?
                            }
                        }
                    }
                    TypeParameterKind::Implementation
                    | TypeParameterKind::Value { .. }
                    | TypeParameterKind::Proof { .. }
                    | TypeParameterKind::Machine { .. }
                    | TypeParameterKind::Proposition { .. }
                    | TypeParameterKind::SomeType => {
                        return Err(unavailable("the open generic argument kind"));
                    }
                };
                parts.push(encoded);
            }
            Ok(compound(TypeForm::Generic, parts))
        }
        _ if parameters.is_empty() => {
            declared_type(declarations, files, reference, Some(owner_path))
        }
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => Err(unavailable("the open alias expansion")),
    }
}

fn open_unit_variant_const_argument(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner_path: &str,
    arg_handle: TypeReferenceHandle,
) -> Result<Option<String>, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let Some(symbol) = syntax.resolved.type_symbol(&syntax.dense_index, arg_handle) else {
        return Ok(None);
    };
    let Some((owner_symbol, ordinal)) = syntax.resolved.variant_owner(symbol) else {
        return Ok(None);
    };
    let mut matches = ast.root_item_handles().iter().copied().filter(|&handle| {
        syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(owner_symbol)
    });
    let (Some(handle), None) = (matches.next(), matches.next()) else {
        return Err(unavailable("one resolved enum owner"));
    };
    let Item::Data(data) = ast.root_item(handle) else {
        return Err(unavailable("a declared enum owner"));
    };
    if data.generic_instance.is_some()
        || !data.lifetime_parameters.is_empty()
        || !ast.items.type_parameters(data.type_parameters).is_empty()
    {
        return Err(unavailable("a closed enum owner"));
    }
    let Some(syntax_trees::item::DataMember::Variant(variant)) =
        ast.items.data_members(data.members).get(ordinal as usize)
    else {
        return Err(unavailable("a declared enum case"));
    };
    if !variant.payload.is_empty() {
        return Err(unavailable("a unit enum case constant"));
    }
    let file = files
        .file_at(data.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .ok_or_else(|| unavailable("the enum case source"))?;
    let owner_local = data.name.as_str(ast);
    if !data.is_public && !file.origin.is_toolchain() {
        return Err(unavailable(format!(
            "private declaration `{owner_local}` in the public type of `{owner_path}`"
        )));
    }
    let owner = if let Some(package) = file.package_identity {
        byte_atom(OwnerForm::Package, &package.digest())
    } else if file.origin.is_toolchain() {
        let digest = files
            .toolchain_source_identity_digest(file.source_id)
            .map_err(unavailable)?;
        byte_atom(OwnerForm::ToolchainSource, &digest)
    } else {
        return Err(unavailable("the enum case owner"));
    };
    let local = format!("{owner_local}::{}", variant.name.as_str(ast));
    let path = match file.origin {
        source_admission::SourceOrigin::Toolchain
        | source_admission::SourceOrigin::ToolchainContract => local,
        source_admission::SourceOrigin::User | source_admission::SourceOrigin::ToolchainLibrary => {
            format!("{}::{local}", file.logical_filename().map_err(unavailable)?)
        }
    };
    let nominal = compound(NameForm::Nominal, [owner, atom(Label::Path, &path)]);
    Ok(Some(atom(IndexForm::ConstName, &nominal)))
}

pub(super) fn extent_expression(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    parameters: &[TypeParameter],
    handle: ExpressionHandle,
) -> Result<String, Vec<Diagnostic>> {
    Extent {
        declarations,
        files,
        parameters,
    }
    .expression(handle, 0)
}

struct Extent<'a> {
    declarations: &'a PackageDeclarations,
    files: &'a SourceMap,
    parameters: &'a [TypeParameter], // Supplies the in-scope const type parameters for `ConstName` bindings.
}
impl Extent<'_> {
    fn expression(
        &self,
        handle: ExpressionHandle,
        depth: usize,
    ) -> Result<String, Vec<Diagnostic>> {
        let syntax = &self.declarations.syntax;
        let ast = &syntax.ast;
        if depth > 64
            || syntax
                .resolved
                .call_route_for_expression(&syntax.dense_index, handle)
                .is_some()
        {
            return Err(unavailable("a built-in fixed-array extent"));
        }
        match ast.expressions.expression(handle) {
            ExpressionNode::Integer(literal) => {
                let number = literal
                    .value_bignum()
                    .ok_or_else(|| unavailable("the integer array extent"))?;
                Ok(atom(IndexForm::Integer, &number.to_string()))
            }
            ExpressionNode::Name {
                members,
                application: None,
            } => {
                let [name] = ast.expressions.identifier_path_members(*members) else {
                    return Err(unavailable("a named extent operand"));
                };
                if let Some(ordinal) = self
                    .parameters
                    .iter()
                    .position(|parameter| parameter.name.as_str(ast) == name.as_str(ast))
                {
                    return Ok(atom(
                        IndexForm::ConstName,
                        &format!("type-parameter:{ordinal}"),
                    ));
                }
                let symbol = syntax
                    .resolved
                    .expression_symbol(&syntax.dense_index, handle)
                    .ok_or_else(|| unavailable("a resolved extent constant"))?;
                let mut matches = ast
                    .root_item_handles()
                    .iter()
                    .copied()
                    .filter(|&candidate| {
                        syntax.resolved.item_symbol(&syntax.dense_index, candidate) == Some(symbol)
                    });
                let (Some(candidate), None) = (matches.next(), matches.next()) else {
                    return Err(unavailable("one extent constant"));
                };
                let Item::Const(value) = ast.root_item(candidate) else {
                    return Err(unavailable("a declared extent constant"));
                };
                if !value.is_public
                    || declared_type(self.declarations, self.files, value.type_reference, None)?
                        != compiler_type_identity("u64")
                {
                    return Err(unavailable("a public unsigned extent constant"));
                }
                let file = self
                    .files
                    .file_at(value.name.source_span())
                    .filter(|file| self.files.source_is_selected(file.source_id))
                    .ok_or_else(|| unavailable("the extent constant source"))?;
                let owner = file
                    .package_identity
                    .ok_or_else(|| unavailable("the extent constant owner"))?;
                let path = format!(
                    "{}::{}",
                    file.logical_filename().map_err(unavailable)?,
                    value.name.as_str(ast)
                );
                let nominal = compound(
                    NameForm::Nominal,
                    [
                        byte_atom(OwnerForm::Package, &owner.digest()),
                        atom(Label::Path, &path),
                    ],
                );
                Ok(atom(IndexForm::ConstName, &nominal))
            }
            ExpressionNode::Binary(binary)
                if binary.policy.operator_suffix().is_empty() && !binary.negation =>
            {
                let operator = match binary.operator {
                    BinaryOperator::Add => IndexForm::Add,
                    BinaryOperator::Subtract => IndexForm::Subtract,
                    BinaryOperator::Multiply => IndexForm::Multiply,
                    BinaryOperator::Divide => IndexForm::Divide,
                    BinaryOperator::Modulo => IndexForm::Modulo,
                    BinaryOperator::Equal
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
                    | BinaryOperator::NotEqual => {
                        // Reject boolean comparisons directly rather than as `unavailable`
                        // because an array extent must always evaluate to an integer.
                        return Err(vec![
                            Diagnostic::error(
                                "a fixed-array extent requires an integer, found `bool`",
                            )
                            .with_source_span(ast.expressions.source_span(handle))
                            .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
                        ]);
                    }
                    BinaryOperator::And
                    | BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOr
                    | BinaryOperator::BitwiseXor
                    | BinaryOperator::Or
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight => {
                        return Err(unavailable("the fixed-array arithmetic operation"));
                    }
                };
                Ok(compound(
                    operator,
                    [
                        self.expression(binary.left, depth + 1)?,
                        self.expression(binary.right, depth + 1)?,
                    ],
                ))
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => Err(unavailable("the integer array extent")),
        }
    }
}
