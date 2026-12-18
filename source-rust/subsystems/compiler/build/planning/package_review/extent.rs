// Reviews public constants and open fixed-array type aliases, preserving extent expressions and declaration coordinates until const arguments are supplied.
use super::{callables::declared_type, declarations::unavailable};
use application_identity::type_identity::{
    compiler_type_identity,
    encoding::{atom, byte_atom, compound},
    vocabulary::{ArrayLengthForm, IndexForm, Label, NameForm, OwnerForm, TypeForm},
};
use diagnostics::Diagnostic;
use review_evidence::record::*;
use source_compiler::{
    compile_product::PackageDeclarations, representations::source_inputs::SourceMap,
};
use syntax_trees::{
    expression::{BinaryOperator, ExpressionHandle, ExpressionNode},
    item::{ConstDefinition, Item, TypeAliasDefinition, TypeParameterKind},
    types::{FixedArrayLength, TypeReferenceNode},
};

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
    let expression = syntax.ast.expressions.expression(constant.value());
    let meaning = match expression {
        ExpressionNode::Integer(literal) if canonical == compiler_type_identity("u64") => {
            PackageReviewConstMeaning::Evaluated(
                literal
                    .value_bignum()
                    .and_then(|number| number.to_string().parse::<u64>().ok())
                    .ok_or_else(|| unavailable("a checked constant integer"))?
                    .to_string(),
            )
        }
        ExpressionNode::Boolean(value) if canonical == compiler_type_identity("bool") => {
            PackageReviewConstMeaning::Evaluated(value.to_string())
        }
        ExpressionNode::Call(call)
            if !call.receiver.is_valid()
                && call.lifetime_arguments.is_empty()
                && call.machine_arguments.is_empty()
                && call.evidence_arguments.is_empty()
                && syntax
                    .ast
                    .expressions
                    .expression_handles(call.arguments)
                    .is_empty() =>
        {
            let symbol = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, constant.value())
                .or_else(|| {
                    syntax
                        .resolved
                        .expression_symbol(&syntax.dense_index, call.callee)
                })
                .ok_or_else(|| unavailable("the evaluated constant"))?;
            let mut owners = syntax
                .ast
                .root_item_handles()
                .iter()
                .copied()
                .filter(|&owner| {
                    syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
                });
            let (Some(owner), None) = (owners.next(), owners.next()) else {
                return Err(unavailable("the evaluated constant"));
            };
            let Item::Machine(callee) = syntax.ast.root_item(owner) else {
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
                callee.name.as_str(&syntax.ast)
            );
            let callee_identity = super::declarations::nominal_identity_from_parts(
                file,
                &path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            PackageReviewConstMeaning::TargetDependent(PackageReviewContractExpression::Call {
                receiver: None,
                target: PackageReviewContractCallTarget::Nominal(callee_identity),
                static_arguments: Vec::new(),
                evidence_arguments: Vec::new(),
                arguments: Vec::new(),
            })
        }
        _ => return Err(unavailable("the evaluated constant")),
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
        let TypeParameterKind::Const { type_reference } = parameter.kind else {
            return Err(unavailable("the alias parameter kind"));
        };
        let canonical = declared_type(declarations, files, type_reference, Some(&identity.path))?;
        if canonical != compiler_type_identity("u64") {
            return Err(unavailable("an unsigned extent parameter"));
        }
        type_parameters.push(PackagePolicyTypeParameter {
            kind: PackagePolicyTypeParameterKind::Const(PackageReviewTypeIdentity { canonical }),
            bounds: PackageReviewDataProperties {
                multiplicity: parameter.bounds.multiplicity,
            },
        });
    }
    let canonical = match ast.type_references.type_reference(alias.expansion) {
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let element = declared_type(declarations, files, *element_type, Some(&identity.path))?;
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
                        alias,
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
            compound(TypeForm::Array, [element, length])
        }
        _ if parameters.is_empty() => {
            declared_type(declarations, files, alias.expansion, Some(&identity.path))?
        }
        _ => return Err(unavailable("the open alias expansion")),
    };
    Ok(PackagePolicyTypeAlias {
        identity,
        lifetime_parameter_count: 0,
        type_parameters,
        conformance_bounds: Vec::new(),
        expansion: PackageReviewTypeIdentity { canonical },
    })
}
struct Extent<'a> {
    declarations: &'a PackageDeclarations,
    files: &'a SourceMap,
    alias: &'a TypeAliasDefinition, // Supplies the in-scope const type parameters for `ConstName` bindings.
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
            ExpressionNode::Name {
                members,
                application: None,
            } => {
                let [name] = ast.expressions.identifier_path_members(*members) else {
                    return Err(unavailable("a named extent operand"));
                };
                if let Some(ordinal) = ast
                    .items
                    .type_parameters(self.alias.type_parameters)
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
                    _ => return Err(unavailable("the fixed-array arithmetic operation")),
                };
                Ok(compound(
                    operator,
                    [
                        self.expression(binary.left, depth + 1)?,
                        self.expression(binary.right, depth + 1)?,
                    ],
                ))
            }
            _ => Err(unavailable("the integer array extent")),
        }
    }
}
