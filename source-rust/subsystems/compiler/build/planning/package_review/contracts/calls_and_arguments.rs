// Static type rendering and callable argument projection for reviewed package contracts.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct MachineCallMode {
    pub(super) public_contract: bool,
    pub(super) allow_proof_result: bool,
}

impl<'a> Scope<'a> {
    pub(super) fn render_contract_static_type(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        argument: &syntax_trees::expression::StaticMachineArgument,
    ) -> Result<String, Vec<Diagnostic>> {
        use application_identity::type_identity::{
            encoding::{atom, byte_atom, compound},
            vocabulary::{Label, NameForm, OwnerForm, TypeForm},
        };
        use review_evidence::record::PackageReviewNominalOwner;
        use syntax_trees::item::Item;
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || unavailable("the checked named target of a contract call");
        if argument.type_reference.is_valid() {
            if let ScopeKind::Callable(_, _, _, public_owner, owner_params, type_params, _, _) =
                self.kind
                && (!owner_params.is_empty() || !type_params.is_empty())
            {
                let mut regions = super::super::traits::TraitRegions {
                    names: &[],
                    count: 0,
                };
                return super::super::traits::trait_member_type(
                    super::super::traits::TraitMemberTypeContext {
                        declarations,
                        files,
                        owner_parameters: owner_params,
                        signature_parameters: type_params,
                        owner_path: public_owner.unwrap_or(""),
                    },
                    argument.type_reference,
                    &mut regions,
                    false,
                    0,
                );
            }
            return super::super::callables::declared_type(
                declarations,
                files,
                argument.type_reference,
                self.public_owner(),
            );
        }
        if argument.const_literal.is_some() || argument.evidence_projection.is_some() {
            return Err(incomplete());
        }
        let last = argument.path.last().ok_or_else(incomplete)?;
        if argument.application.is_none() && argument.path.len() == 1 {
            if primitive_operand_type(last.as_str(ast)).is_some() {
                return Ok(application_identity::type_identity::compiler_type_identity(
                    last.as_str(ast),
                ));
            }
            if let ScopeKind::Callable(_, _, _, _, owner_params, type_params, _, _) = self.kind
                && owner_params.iter().chain(type_params.iter()).any(|param| {
                    matches!(param.kind, syntax_trees::item::TypeParameterKind::Type)
                        && param.name.as_str(ast) == last.as_str(ast)
                })
            {
                return Ok(compound(
                    TypeForm::Named,
                    [atom(Label::Name, last.as_str(ast))],
                ));
            }
        }
        let symbol = syntax
            .resolved
            .static_argument_symbol(&syntax.dense_index, argument)
            .or_else(|| syntax.resolved.static_machine_argument(last.source_span()))
            .ok_or_else(incomplete)?;
        let mut owners = ast.root_item_handles().iter().copied().filter(|&owner| {
            syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
        });
        let (Some(owner), None) = (owners.next(), owners.next()) else {
            return Err(incomplete());
        };
        let (name, is_public) = match ast.root_item(owner) {
            Item::Data(data) => (&data.name, data.is_public),
            Item::Domain(domain) => (&domain.name, domain.is_public),
            Item::TypeAlias(alias) => (&alias.name, alias.is_public),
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
        if self.public_owner().is_some() && !is_public && !file.origin.is_toolchain() {
            return Err(incomplete());
        }
        let path = format!(
            "{}::{}",
            file.logical_filename().map_err(unavailable)?,
            name.as_str(ast)
        );
        let identity = super::super::declarations::nominal_identity_from_parts(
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
        if let Some(app) = argument.application.as_ref() {
            if app.member.is_valid() || !app.lifetime_arguments.is_empty() {
                return Err(incomplete());
            }
            let mut parts = Vec::with_capacity(1 + app.arguments.len());
            parts.push(atom(Label::Name, &nominal));
            for sub in app.arguments.iter() {
                parts.push(self.render_contract_static_type(declarations, files, sub)?);
            }
            Ok(compound(TypeForm::Generic, parts))
        } else {
            Ok(compound(TypeForm::Named, [atom(Label::Name, &nominal)]))
        }
    }

    pub(super) fn contract_argument(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        handle: ExpressionHandle,
        depth: usize,
    ) -> Result<Expression, Vec<Diagnostic>> {
        use language_core::ReferenceAccess;
        use numeric_literals::FloatFormat;
        use review_evidence::record::{
            PackageReviewContractCallTarget, PackageReviewFloatLiteral,
            PackageReviewReferenceAccess,
        };
        if depth > 64 {
            return Err(unavailable("the checked named target of a contract call"));
        }
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || unavailable("the checked named target of a contract call");
        match ast.expressions.expression(handle) {
            ExpressionNode::Cast(cast_handle) => {
                let cast = ast.expressions.cast(*cast_handle);
                use language_core::cast_form::CastForm;
                use review_evidence::record::{
                    PackageReviewArithmeticDomain, PackageReviewCastForm,
                };
                if let Ok((expr, _)) = self.arithmetic_operand(declarations, handle, depth + 1) {
                    return Ok(expr);
                }
                if cast.form == CastForm::Value
                    && cast.semantic_domain.is_empty()
                    && cast.semantic_domain_arguments.is_empty()
                    && cast.target_type.is_valid()
                {
                    let value_expression =
                        self.contract_argument(declarations, files, cast.value, depth + 1)?;
                    let canonical = super::super::callables::declared_type(
                        declarations,
                        files,
                        cast.target_type,
                        self.public_owner(),
                    )?;
                    return Ok(Expression::Cast {
                        value: Box::new(value_expression),
                        target: PackageReviewTypeIdentity { canonical },
                        arithmetic_domain: PackageReviewArithmeticDomain::Exact,
                        semantic_domain: None,
                        semantic_domain_arguments: Vec::new(),
                        form: PackageReviewCastForm::Value,
                    });
                }
                Err(incomplete())
            }
            ExpressionNode::Borrow(borrow) => {
                let access = match borrow.access {
                    ReferenceAccess::Shared => PackageReviewReferenceAccess::Shared,
                    ReferenceAccess::Mutable => PackageReviewReferenceAccess::Mutable,
                    ReferenceAccess::WriteOnly => PackageReviewReferenceAccess::WriteOnly,
                };
                let target =
                    self.contract_argument(declarations, files, borrow.target, depth + 1)?;
                Ok(Expression::Reference {
                    access,
                    target: Box::new(target),
                })
            }
            ExpressionNode::Indexed(indexed) => {
                let collection =
                    self.contract_argument(declarations, files, indexed.collection, depth + 1)?;
                let (index_expression, index_carrier) =
                    self.arithmetic_operand(declarations, indexed.index, depth + 1)?;
                if !matches!(
                    index_carrier,
                    OperandType::Integer(_) | OperandType::Literal(_)
                ) {
                    return Err(unavailable("an integer collection index"));
                }
                Ok(Expression::Indexed {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    collection: Box::new(collection),
                    index: Box::new(index_expression),
                })
            }
            ExpressionNode::Float(spelling) => {
                let literal = spelling
                    .literal(ast)
                    .ok_or_else(|| unavailable("the floating comparison literal"))?;
                let format = literal.landing().unwrap_or(FloatFormat::F64);
                let value = match format {
                    FloatFormat::F32 => PackageReviewFloatLiteral::F32(literal.f32_bits()),
                    FloatFormat::F64 => {
                        PackageReviewFloatLiteral::F64(literal.value_f64().to_bits())
                    }
                };
                Ok(Expression::Float(value))
            }
            ExpressionNode::Name {
                application: None, ..
            } if syntax
                .resolved
                .expression_symbol(&syntax.dense_index, handle)
                .and_then(|sym| syntax.resolved.variant_owner(sym))
                .is_some() =>
            {
                let (parent, ordinal) = syntax
                    .resolved
                    .expression_symbol(&syntax.dense_index, handle)
                    .and_then(|sym| syntax.resolved.variant_owner(sym))
                    .ok_or_else(incomplete)?;
                let mut owners = ast.root_item_handles().iter().copied().filter(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
                });
                let (Some(data_handle), None) = (owners.next(), owners.next()) else {
                    return Err(incomplete());
                };
                let syntax_trees::item::Item::Data(data) = ast.root_item(data_handle) else {
                    return Err(incomplete());
                };
                let data_file = files
                    .file_at(data.name.source_span())
                    .filter(|file| files.source_is_selected(file.source_id))
                    .ok_or_else(incomplete)?;
                if self.public_owner().is_some()
                    && !data.is_public
                    && !data_file.origin.is_toolchain()
                {
                    return Err(incomplete());
                }
                let variant = ast
                    .items
                    .data_members(data.members)
                    .iter()
                    .filter_map(|member| match member {
                        DataMember::Variant(variant) => Some(variant),
                        DataMember::Field(_) | DataMember::Retired(_) => None,
                    })
                    .nth(ordinal as usize)
                    .ok_or_else(incomplete)?;
                let data_path = format!(
                    "{}::{}",
                    data_file.logical_filename().map_err(unavailable)?,
                    data.name.as_str(ast)
                );
                let data_identity = super::super::declarations::nominal_identity_from_parts(
                    data_file,
                    &data_path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                let mut case_identity = data_identity.clone();
                case_identity.path.push_str("::");
                case_identity.path.push_str(variant.name.as_str(ast));
                Ok(Expression::Constructor {
                    data: data_identity,
                    case: Some(case_identity),
                    fields: Vec::new(),
                })
            }
            ExpressionNode::StructLiteral(literal_handle) => {
                let literal = ast.expressions.struct_literal(*literal_handle);
                let (parent, ordinal) = syntax
                    .resolved
                    .expression_symbol(&syntax.dense_index, handle)
                    .and_then(|sym| {
                        syntax
                            .resolved
                            .variant_owner(sym)
                            .map(|(owner, ordinal)| (owner, Some(ordinal)))
                            .or(Some((sym, None)))
                    })
                    .ok_or_else(incomplete)?;
                let mut owners = ast.root_item_handles().iter().copied().filter(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
                });
                let (Some(data_handle), None) = (owners.next(), owners.next()) else {
                    return Err(incomplete());
                };
                let syntax_trees::item::Item::Data(data) = ast.root_item(data_handle) else {
                    return Err(incomplete());
                };
                let data_file = files
                    .file_at(data.name.source_span())
                    .filter(|file| files.source_is_selected(file.source_id))
                    .ok_or_else(incomplete)?;
                if self.public_owner().is_some()
                    && !data.is_public
                    && !data_file.origin.is_toolchain()
                {
                    return Err(incomplete());
                }
                let data_path = format!(
                    "{}::{}",
                    data_file.logical_filename().map_err(unavailable)?,
                    data.name.as_str(ast)
                );
                let data_identity = super::super::declarations::nominal_identity_from_parts(
                    data_file,
                    &data_path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                let case_identity = if let Some(ord) = ordinal {
                    let variant = ast
                        .items
                        .data_members(data.members)
                        .iter()
                        .filter_map(|member| match member {
                            DataMember::Variant(variant) => Some(variant),
                            DataMember::Field(_) | DataMember::Retired(_) => None,
                        })
                        .nth(ord as usize)
                        .ok_or_else(incomplete)?;
                    let mut case_identity = data_identity.clone();
                    case_identity.path.push_str("::");
                    case_identity.path.push_str(variant.name.as_str(ast));
                    Some(case_identity)
                } else {
                    None
                };
                let mut fields = Vec::new();
                for field in ast.expressions.struct_fields(literal.fields) {
                    let mut f_id = case_identity.as_ref().unwrap_or(&data_identity).clone();
                    f_id.path.push_str("::");
                    f_id.path.push_str(field.name.as_str(ast));
                    let value =
                        self.contract_argument(declarations, files, field.value, depth + 1)?;
                    fields.push(review_evidence::record::PackageReviewConstructorField {
                        field: f_id,
                        value,
                    });
                }
                fields.sort_by(|left, right| left.field.cmp(&right.field));
                Ok(Expression::Constructor {
                    data: data_identity,
                    case: case_identity,
                    fields,
                })
            }
            ExpressionNode::Call(_) if declarations.is_integer_embed(handle) => {
                let (expr, _) = self.arithmetic_operand(declarations, handle, depth + 1)?;
                Ok(expr)
            }
            ExpressionNode::Call(call) => {
                // Content proof builtins: `old(@place)` and `separate(a, b, ...)`.
                if call.callee.is_valid()
                    && !call.receiver.is_valid()
                    && call.lifetime_arguments.is_empty()
                    && call.machine_arguments.is_empty()
                    && call.evidence_arguments.is_empty()
                    && let ExpressionNode::Name {
                        members,
                        application: None,
                    } = ast.expressions.expression(call.callee)
                    && let [ident] = ast.expressions.identifier_path_members(*members)
                {
                    let builtin = match ident.as_str(ast) {
                        "old" => Some(symbols::BuiltinFunction::ContentOld),
                        "separate" => Some(symbols::BuiltinFunction::ContentSeparate),
                        "remainder" => Some(symbols::BuiltinFunction::MeasureRemainder),
                        _ => None,
                    };
                    if let Some(builtin) = builtin {
                        let mut arguments = Vec::new();
                        for &arg in ast.expressions.expression_handles(call.arguments) {
                            arguments.push(self.contract_argument(
                                declarations,
                                files,
                                arg,
                                depth + 1,
                            )?);
                        }
                        return Ok(Expression::Call {
                            receiver: None,
                            target: PackageReviewContractCallTarget::BuiltinFunction(builtin),
                            static_arguments: Vec::new(),
                            evidence_arguments: Vec::new(),
                            arguments,
                        });
                    }
                }
                if let Some(expr) = self.mathematical_predicate_call(
                    declarations,
                    files,
                    self.public_owner().is_some(),
                    handle,
                    call,
                )? {
                    return Ok(expr);
                }
                let (expr, _) = self.machine_call_inner(
                    declarations,
                    files,
                    handle,
                    call,
                    MachineCallMode {
                        public_contract: self.public_owner().is_some(),
                        allow_proof_result: true,
                    },
                    depth,
                )?;
                Ok(expr)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {
                if let Ok((expr, _)) = self.arithmetic_operand(declarations, handle, depth + 1) {
                    return Ok(expr);
                }
                let (expr, _) = self.place_expression(declarations, handle)?;
                Ok(expr)
            }
        }
    }

    pub(super) fn machine_value_call(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        public_contract: bool,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        depth: usize,
    ) -> Result<(Expression, OperandType), Vec<Diagnostic>> {
        let (expression, carrier) = self.machine_call_inner(
            declarations,
            files,
            handle,
            call,
            MachineCallMode {
                public_contract,
                allow_proof_result: false,
            },
            depth,
        )?;
        Ok((
            expression,
            carrier.ok_or_else(|| unavailable("the checked named target of a contract call"))?,
        ))
    }

    pub(super) fn machine_call_inner(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        mode: MachineCallMode,
        depth: usize,
    ) -> Result<(Expression, Option<OperandType>), Vec<Diagnostic>> {
        use language_core::data_layout_queries::DataLayoutQueryKind;
        use review_evidence::record::{
            PackageReviewContractCallTarget, PackageReviewLayoutQueryKind,
        };
        let MachineCallMode {
            public_contract,
            allow_proof_result,
        } = mode;

        if depth > 64 {
            return Err(unavailable("the checked named target of a contract call"));
        }
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || unavailable("the checked named target of a contract call");

        if let Some(query) = declarations.data_layout_query(handle) {
            if call.receiver.is_valid()
                || !call.lifetime_arguments.is_empty()
                || !call.evidence_arguments.is_empty()
                || !ast
                    .expressions
                    .expression_handles(call.arguments)
                    .is_empty()
            {
                return Err(incomplete());
            }
            let (owner_parameters, local_parameters) = match self.kind {
                ScopeKind::Data(_, data, _, _) => {
                    (ast.items.type_parameters(data.type_parameters), &[][..])
                }
                ScopeKind::Domain(domain, _) => {
                    (ast.items.type_parameters(domain.type_parameters), &[][..])
                }
                ScopeKind::Callable(_, _, _, _, owner_params, sig_params, _, _) => {
                    (owner_params, sig_params)
                }
                ScopeKind::MathematicalDefinition(_, _, _) => (&[][..], &[][..]),
            };
            let operand = super::super::extent::layout_query_operand(
                declarations,
                files,
                self.public_owner(),
                owner_parameters,
                local_parameters,
                call,
            )?;
            let kind = match query {
                DataLayoutQueryKind::Size => PackageReviewLayoutQueryKind::Size,
                DataLayoutQueryKind::Alignment => PackageReviewLayoutQueryKind::Alignment,
            };
            return Ok((
                Expression::LayoutQuery { kind, operand },
                Some(OperandType::Integer(LandedIntegerType::U64)),
            ));
        }

        if (call.receiver.is_valid() && !call.target_is_static)
            || !call.lifetime_arguments.is_empty()
            || !call.machine_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
        {
            return Err(incomplete());
        }
        let symbol = syntax
            .resolved
            .expression_symbol(&syntax.dense_index, handle)
            .or_else(|| {
                syntax
                    .resolved
                    .expression_symbol(&syntax.dense_index, call.callee)
            })
            .ok_or_else(incomplete)?;
        let mut owners = ast.root_item_handles().iter().copied().filter(|&owner| {
            syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
        });
        let root_machine = match (owners.next(), owners.next()) {
            (Some(owner), None) => match ast.root_item(owner) {
                syntax_trees::item::Item::Machine(callee) => Some(callee),
                syntax_trees::item::Item::Capability(_)
                | syntax_trees::item::Item::Conformance(_)
                | syntax_trees::item::Item::Const(_)
                | syntax_trees::item::Item::Data(_)
                | syntax_trees::item::Item::Domain(_)
                | syntax_trees::item::Item::Measure(_)
                | syntax_trees::item::Item::Package(_)
                | syntax_trees::item::Item::Use(_)
                | syntax_trees::item::Item::Trait(_)
                | syntax_trees::item::Item::TypeAlias(_) => None,
            },
            _ => None,
        };
        if root_machine.is_none() {
            // Check conformance methods (`Canonical::multiply`) and trait requirements (`IndexSemiring::multiply`).
            if let Some(conf_symbol) = syntax.resolved.conformance_member_owner(symbol) {
                let mut conf_owners = ast.root_item_handles().iter().copied().filter(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(conf_symbol)
                });
                let (Some(conf_handle), None) = (conf_owners.next(), conf_owners.next()) else {
                    return Err(incomplete());
                };
                let syntax_trees::item::Item::Conformance(conformance) = ast.root_item(conf_handle)
                else {
                    return Err(incomplete());
                };
                let members = ast.items.conformance_members(conformance.members);
                let callee = members
                    .iter()
                    .enumerate()
                    .find_map(|(ordinal, member)| {
                        if syntax
                            .resolved
                            .conformance_member_symbol(conf_symbol.raw(), ordinal)
                            == Some(symbol)
                        {
                            match member {
                                syntax_trees::item::ConformanceMember::Machine(member)
                                | syntax_trees::item::ConformanceMember::Synthesized(member) => {
                                    Some(member)
                                }
                                syntax_trees::item::ConformanceMember::TraitDefault { .. }
                                | syntax_trees::item::ConformanceMember::Selection { .. } => None,
                            }
                        } else {
                            None
                        }
                    })
                    .ok_or_else(incomplete)?;
                let file = files
                    .file_at(callee.name.source_span())
                    .filter(|file| {
                        files.source_is_selected(file.source_id)
                            && (file.origin.is_toolchain() || file.package_identity.is_some())
                    })
                    .ok_or_else(incomplete)?;
                if public_contract && !conformance.is_public && !file.origin.is_toolchain() {
                    return Err(incomplete());
                }
                let state = ast
                    .items
                    .state_handles(callee.states)
                    .first()
                    .map(|&state_handle| ast.items.state(state_handle))
                    .ok_or_else(incomplete)?;
                if !state.return_type.is_valid() {
                    return Err(incomplete());
                }
                let return_carrier = if allow_proof_result {
                    comparison_scalar(declarations, state.return_type).ok()
                } else {
                    Some(comparison_scalar(declarations, state.return_type)?)
                };
                let parameters = ast.items.state_parameters(state.parameters);
                let actual = ast.expressions.expression_handles(call.arguments);
                if actual.len() != parameters.len() {
                    return Err(incomplete());
                }
                let mut arguments = Vec::with_capacity(actual.len());
                for (&argument, &parameter) in actual.iter().zip(parameters) {
                    let parameter = ast.items.state_parameter(parameter);
                    if let Ok(expected) = comparison_scalar(declarations, parameter.type_reference)
                    {
                        let (value, carrier) =
                            self.arithmetic_operand(declarations, argument, depth + 1)?;
                        if !carrier.compatible(expected) {
                            return Err(unavailable(
                                "a predicate whose clause operand types differ",
                            ));
                        }
                        arguments.push(value);
                    } else {
                        arguments.push(self.contract_argument(
                            declarations,
                            files,
                            argument,
                            depth + 1,
                        )?);
                    }
                }
                let conf_name = conformance
                    .alias
                    .as_ref()
                    .map(|id| id.as_str(ast))
                    .unwrap_or_else(|| conformance.trait_name.as_str(ast));
                let path = format!(
                    "{}::{conf_name}::{}",
                    file.logical_filename().map_err(unavailable)?,
                    callee.name.as_str(ast)
                );
                let identity = super::super::declarations::nominal_identity_from_parts(
                    file,
                    &path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                return Ok((
                    Expression::Call {
                        receiver: None,
                        target: PackageReviewContractCallTarget::Nominal(identity),
                        static_arguments: Vec::new(),
                        evidence_arguments: Vec::new(),
                        arguments,
                    },
                    return_carrier,
                ));
            }
            if let Some((trait_symbol, ordinal)) = syntax.resolved.trait_method(symbol) {
                let mut trait_owners = ast.root_item_handles().iter().copied().filter(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(trait_symbol)
                });
                let (Some(trait_handle), None) = (trait_owners.next(), trait_owners.next()) else {
                    return Err(incomplete());
                };
                let syntax_trees::item::Item::Trait(trait_def) = ast.root_item(trait_handle) else {
                    return Err(incomplete());
                };
                let signature_handle = *ast
                    .items
                    .state_signatures(trait_def.machines)
                    .get(ordinal as usize)
                    .ok_or_else(incomplete)?;
                let signature = ast.items.state_signature(signature_handle);
                let file = files
                    .file_at(trait_def.name.source_span())
                    .filter(|file| {
                        files.source_is_selected(file.source_id)
                            && (file.origin.is_toolchain() || file.package_identity.is_some())
                    })
                    .ok_or_else(incomplete)?;
                if public_contract && !trait_def.is_public && !file.origin.is_toolchain() {
                    return Err(incomplete());
                }
                if !signature.return_type.is_valid() {
                    return Err(incomplete());
                }
                let return_carrier = if allow_proof_result {
                    comparison_scalar(declarations, signature.return_type).ok()
                } else {
                    Some(comparison_scalar(declarations, signature.return_type)?)
                };
                let parameters = ast.items.state_parameters(signature.parameters);
                let actual = ast.expressions.expression_handles(call.arguments);
                if actual.len() != parameters.len() {
                    return Err(incomplete());
                }
                let mut arguments = Vec::with_capacity(actual.len());
                for (&argument, &parameter) in actual.iter().zip(parameters) {
                    let parameter = ast.items.state_parameter(parameter);
                    if let Ok(expected) = comparison_scalar(declarations, parameter.type_reference)
                    {
                        let (value, carrier) =
                            self.arithmetic_operand(declarations, argument, depth + 1)?;
                        if !carrier.compatible(expected) {
                            return Err(unavailable(
                                "a predicate whose clause operand types differ",
                            ));
                        }
                        arguments.push(value);
                    } else {
                        arguments.push(self.contract_argument(
                            declarations,
                            files,
                            argument,
                            depth + 1,
                        )?);
                    }
                }
                let path = format!(
                    "{}::{}::{}",
                    file.logical_filename().map_err(unavailable)?,
                    trait_def.name.as_str(ast),
                    signature.name.as_str(ast)
                );
                let identity = super::super::declarations::nominal_identity_from_parts(
                    file,
                    &path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                return Ok((
                    Expression::Call {
                        receiver: None,
                        target: PackageReviewContractCallTarget::Nominal(identity),
                        static_arguments: Vec::new(),
                        evidence_arguments: Vec::new(),
                        arguments,
                    },
                    return_carrier,
                ));
            }
            return Err(incomplete());
        }
        let callee = root_machine.unwrap();
        let file = files
            .file_at(callee.name.source_span())
            .filter(|file| {
                files.source_is_selected(file.source_id)
                    && (file.origin.is_toolchain() || file.package_identity.is_some())
            })
            .ok_or_else(incomplete)?;
        if callee.bodyless
            && file.origin.is_toolchain()
            && matches!(
                file.logical_filename().ok().as_deref(),
                Some("hardware/x86_64.omg" | "hardware/aarch64.omg")
            )
            && callee.name.as_str(ast) == "cpu_supports"
        {
            let actual = ast.expressions.expression_handles(call.arguments);
            let [argument] = actual else {
                return Err(incomplete());
            };
            let (parent, ordinal) = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, *argument)
                .and_then(|sym| syntax.resolved.variant_owner(sym))
                .ok_or_else(incomplete)?;
            let mut data_owners = ast.root_item_handles().iter().copied().filter(|&item| {
                syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
            });
            let (Some(data_handle), None) = (data_owners.next(), data_owners.next()) else {
                return Err(incomplete());
            };
            let syntax_trees::item::Item::Data(feature_data) = ast.root_item(data_handle) else {
                return Err(incomplete());
            };
            let variant = ast
                .items
                .data_members(feature_data.members)
                .iter()
                .filter_map(|member| match member {
                    DataMember::Variant(variant) => Some(variant),
                    DataMember::Field(_) | DataMember::Retired(_) => None,
                })
                .nth(ordinal as usize)
                .ok_or_else(incomplete)?;
            let data_file = files
                .file_at(feature_data.name.source_span())
                .filter(|file| files.source_is_selected(file.source_id))
                .ok_or_else(incomplete)?;
            let data_path = format!(
                "{}::{}",
                data_file.logical_filename().map_err(unavailable)?,
                feature_data.name.as_str(ast)
            );
            let data_identity = super::super::declarations::nominal_identity_from_parts(
                data_file,
                &data_path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            let mut case_identity = data_identity.clone();
            case_identity.path.push_str("::");
            case_identity.path.push_str(variant.name.as_str(ast));
            let callee_path = format!(
                "{}::{}",
                file.logical_filename().map_err(unavailable)?,
                callee.name.as_str(ast)
            );
            let callee_identity = super::super::declarations::nominal_identity_from_parts(
                file,
                &callee_path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            return Ok((
                Expression::Call {
                    receiver: None,
                    target: PackageReviewContractCallTarget::Nominal(callee_identity),
                    static_arguments: Vec::new(),
                    evidence_arguments: Vec::new(),
                    arguments: vec![Expression::Constructor {
                        data: data_identity,
                        case: Some(case_identity),
                        fields: Vec::new(),
                    }],
                },
                Some(OperandType::Boolean),
            ));
        }
        if callee.bodyless
            && file.origin.is_toolchain()
            && file.logical_filename().ok().as_deref() == Some("collections/byte_observation.omg")
        {
            use review_evidence::record::PackageReviewByteSequencePredicate;
            let predicate = match callee.name.as_str(ast) {
                "valid_utf8" => PackageReviewByteSequencePredicate::ValidUtf8,
                "no_nul" => PackageReviewByteSequencePredicate::NoNul,
                "ascii_only" => PackageReviewByteSequencePredicate::AsciiOnly,
                "non_empty" => PackageReviewByteSequencePredicate::NonEmpty,
                _ => return Err(incomplete()),
            };
            let actual = ast.expressions.expression_handles(call.arguments);
            let [argument] = actual else {
                return Err(incomplete());
            };
            let argument_expression = self.byte_slice_borrow_argument(declarations, *argument)?;
            return Ok((
                Expression::Call {
                    receiver: None,
                    target: PackageReviewContractCallTarget::ByteSequencePredicate(predicate),
                    static_arguments: Vec::new(),
                    evidence_arguments: Vec::new(),
                    arguments: vec![argument_expression],
                },
                Some(OperandType::Boolean),
            ));
        }
        if (callee.bodyless && !(allow_proof_result && file.origin.is_toolchain()))
            || callee.boundary
            || !callee.type_parameters.is_empty()
            || !callee.lifetime_parameters.is_empty()
            || (!callee.satisfies.is_empty() && !allow_proof_result)
            || !callee.conformance_bounds.is_empty()
            || (public_contract && !callee.is_public && !file.origin.is_toolchain())
        {
            return Err(incomplete());
        }
        let state = ast
            .items
            .state_handles(callee.states)
            .first()
            .map(|&state| ast.items.state(state))
            .ok_or_else(incomplete)?;
        if !state.return_type.is_valid() {
            return Err(incomplete());
        }
        let return_carrier = if allow_proof_result {
            comparison_scalar(declarations, state.return_type).ok()
        } else {
            Some(comparison_scalar(declarations, state.return_type)?)
        };
        let parameters = ast.items.state_parameters(state.parameters);
        let actual = ast.expressions.expression_handles(call.arguments);
        if actual.len() != parameters.len() {
            return Err(incomplete());
        }
        let mut arguments = Vec::with_capacity(actual.len());
        for (&argument, &parameter) in actual.iter().zip(parameters) {
            let parameter = ast.items.state_parameter(parameter);
            if parameter.is_const || parameter.is_mutable {
                return Err(incomplete());
            }
            if let Ok(expected) = comparison_scalar(declarations, parameter.type_reference) {
                let (value, carrier) = if allow_proof_result {
                    match self.arithmetic_operand(declarations, argument, depth + 1) {
                        Ok(pair) => pair,
                        Err(_) => (
                            self.contract_argument(declarations, files, argument, depth + 1)?,
                            expected,
                        ),
                    }
                } else {
                    self.arithmetic_operand(declarations, argument, depth + 1)?
                };
                if !carrier.compatible(expected) {
                    return Err(unavailable("a predicate whose clause operand types differ"));
                }
                arguments.push(value);
            } else if allow_proof_result {
                arguments.push(self.contract_argument(declarations, files, argument, depth + 1)?);
            } else {
                let value = self.non_scalar_argument(
                    declarations,
                    files,
                    argument,
                    parameter.type_reference,
                )?;
                arguments.push(value);
            }
        }
        let path = format!(
            "{}::{}",
            file.logical_filename().map_err(unavailable)?,
            callee.name.as_str(ast)
        );
        let identity = super::super::declarations::nominal_identity_from_parts(
            file,
            &path,
            files.toolchain_source_identities().map_err(unavailable)?,
        )?;
        Ok((
            Expression::Call {
                receiver: None,
                target: PackageReviewContractCallTarget::Nominal(identity),
                static_arguments: Vec::new(),
                evidence_arguments: Vec::new(),
                arguments,
            },
            return_carrier,
        ))
    }

    pub(super) fn byte_slice_borrow_argument(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
    ) -> Result<Expression, Vec<Diagnostic>> {
        use language_core::ReferenceAccess;
        use review_evidence::record::PackageReviewReferenceAccess;

        let ast = &declarations.syntax.ast;
        let ExpressionNode::Borrow(borrow) = ast.expressions.expression(handle) else {
            let (place_expr, mut place_ref) = self.place_expression(declarations, handle)?;
            while let TypeReferenceNode::Constrained { base_type, .. } =
                ast.type_references.type_reference(place_ref)
            {
                place_ref = *base_type;
            }
            let TypeReferenceNode::Reference {
                access: ReferenceAccess::Shared,
                referee,
                ..
            } = ast.type_references.type_reference(place_ref)
            else {
                return Err(unavailable("a checked predicate operand"));
            };
            let mut slice_ref = *referee;
            while let TypeReferenceNode::Constrained { base_type, .. } =
                ast.type_references.type_reference(slice_ref)
            {
                slice_ref = *base_type;
            }
            let TypeReferenceNode::Slice { element_type } =
                ast.type_references.type_reference(slice_ref)
            else {
                return Err(unavailable("a checked predicate operand"));
            };
            if comparison_scalar(declarations, *element_type)?
                != OperandType::Integer(LandedIntegerType::U8)
            {
                return Err(unavailable("a checked predicate operand"));
            }
            return Ok(place_expr);
        };
        if borrow.access != ReferenceAccess::Shared {
            return Err(unavailable("a checked predicate operand"));
        }
        let target_expression = match ast.expressions.expression(borrow.target) {
            ExpressionNode::Indexed(indexed) => {
                let ExpressionNode::Range(range) = ast.expressions.expression(indexed.index) else {
                    return Err(unavailable("a checked predicate operand"));
                };
                if range.start.is_valid() || range.end.is_valid() || range.end_inclusive {
                    return Err(unavailable("a checked predicate operand"));
                }
                let (collection_expression, collection_ref) =
                    self.place_expression(declarations, indexed.collection)?;
                let element_type = match ast.type_references.type_reference(collection_ref) {
                    TypeReferenceNode::Slice { element_type }
                    | TypeReferenceNode::FixedArray { element_type, .. } => *element_type,
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => {
                        return Err(unavailable("a checked predicate operand"));
                    }
                };
                if comparison_scalar(declarations, element_type)?
                    != OperandType::Integer(LandedIntegerType::U8)
                {
                    return Err(unavailable("a checked predicate operand"));
                }
                Expression::Indexed {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    collection: Box::new(collection_expression),
                    index: Box::new(Expression::Range {
                        start: None,
                        end: None,
                        end_inclusive: false,
                    }),
                }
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
            | ExpressionNode::Integer(_)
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
            | ExpressionNode::ZeroValue(_) => {
                let (place_expr, place_ref) = self.place_expression(declarations, borrow.target)?;
                let TypeReferenceNode::Slice { element_type } =
                    ast.type_references.type_reference(place_ref)
                else {
                    return Err(unavailable("a checked predicate operand"));
                };
                if comparison_scalar(declarations, *element_type)?
                    != OperandType::Integer(LandedIntegerType::U8)
                {
                    return Err(unavailable("a checked predicate operand"));
                }
                place_expr
            }
        };
        Ok(Expression::Reference {
            access: PackageReviewReferenceAccess::Shared,
            target: Box::new(target_expression),
        })
    }

    pub(super) fn non_scalar_argument(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        handle: ExpressionHandle,
        expected_type: TypeReferenceHandle,
    ) -> Result<Expression, Vec<Diagnostic>> {
        use language_core::ReferenceAccess;
        use review_evidence::record::PackageReviewReferenceAccess;

        let ast = &declarations.syntax.ast;
        let expected_canonical = super::super::callables::declared_type(
            declarations,
            files,
            expected_type,
            self.public_owner(),
        )?;
        if let ExpressionNode::Borrow(borrow) = ast.expressions.expression(handle) {
            if borrow.access != ReferenceAccess::Shared {
                return Err(unavailable("a checked predicate operand"));
            }
            let TypeReferenceNode::Reference {
                access: ReferenceAccess::Shared,
                referee,
                ..
            } = ast.type_references.type_reference(expected_type)
            else {
                return Err(unavailable("a predicate whose clause operand types differ"));
            };
            let (target_expression, target_ref) =
                self.place_expression(declarations, borrow.target)?;
            let actual_target = super::super::callables::declared_type(
                declarations,
                files,
                target_ref,
                self.public_owner(),
            )?;
            let expected_target = super::super::callables::declared_type(
                declarations,
                files,
                *referee,
                self.public_owner(),
            )?;
            if actual_target != expected_target {
                return Err(unavailable("a predicate whose clause operand types differ"));
            }
            return Ok(Expression::Reference {
                access: PackageReviewReferenceAccess::Shared,
                target: Box::new(target_expression),
            });
        }
        let (expression, actual_ref) = self.place_expression(declarations, handle)?;
        let actual_canonical = super::super::callables::declared_type(
            declarations,
            files,
            actual_ref,
            self.public_owner(),
        )?;
        if actual_canonical != expected_canonical {
            let shared_reborrow = matches!(
                (
                    ast.type_references.type_reference(actual_ref),
                    ast.type_references.type_reference(expected_type),
                ),
                (
                    TypeReferenceNode::Reference {
                        access: ReferenceAccess::Mutable,
                        referee: actual_referee,
                        ..
                    },
                    TypeReferenceNode::Reference {
                        access: ReferenceAccess::Shared,
                        referee: expected_referee,
                        ..
                    },
                ) if super::super::callables::declared_type(
                    declarations,
                    files,
                    *actual_referee,
                    self.public_owner(),
                )
                .ok()
                    == super::super::callables::declared_type(
                        declarations,
                        files,
                        *expected_referee,
                        self.public_owner(),
                    )
                    .ok()
            );
            if !shared_reborrow {
                return Err(unavailable("a predicate whose clause operand types differ"));
            }
        }
        Ok(expression)
    }
}
