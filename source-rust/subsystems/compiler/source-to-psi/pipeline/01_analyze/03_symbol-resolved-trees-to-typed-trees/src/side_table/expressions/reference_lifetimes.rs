// Return reference lifetimes, reference source checks, layout storage peeling, and struct-literal field lifetimes.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn check_return_reference_lifetime(
        &mut self,
        expression: ExpressionHandle,
        return_type: TypeId,
    ) {
        if self.typed.type_pool.kind(return_type) != Some(TypeKind::Reference) {
            self.check_escaping_local_borrow_return(expression, return_type);
            if self.state_return_type_ref.is_valid() {
                self.check_struct_literal_field_lifetimes(
                    expression,
                    self.state_return_type_ref,
                    return_type,
                );
            }
            return;
        }
        self.bump_borrow_checks();
        if self.state_return_lifetime.is_some()
            && matches!(
                self.ast.expressions.expression(expression),
                ExpressionNode::Call(_)
            )
        {
            for source in self.returned_borrow_sources(expression) {
                self.check_reference_source(source, return_type);
            }
        } else {
            self.check_reference_source(expression, return_type);
        }
    }

    pub(super) fn check_reference_source(
        &mut self,
        expression: ExpressionHandle,
        return_type: TypeId,
    ) {
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Name { members, .. } => {
                let Some(ret_lt) = self.state_return_lifetime else {
                    return;
                };
                if let Some(ident) = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()
                {
                    let name = ident.as_str(self.ast);
                    if let Some((_, param_lt_opt)) = self
                        .state_parameter_lifetimes
                        .iter()
                        .rev()
                        .find(|(param_name, _)| *param_name == name)
                    {
                        let compatible = match param_lt_opt {
                            Some(parameter) => {
                                *parameter == ret_lt || *parameter == LifetimeBinding::Static
                            }
                            None => false,
                        };
                        if !compatible {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidLifetimeArgument,
                                self.ast.expressions.source_span(expression),
                                Some(return_type),
                                None,
                                self.receiving.describe("a result lifetime relates the returned view to the input of that lifetime, but this input does not provide it".into()),
                            );
                        }
                    }
                }
            }
            ExpressionNode::Borrow(borrow) => {
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(borrow.target)
                    && let Some(ident) = self
                        .ast
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                {
                    let name = ident.as_str(self.ast);
                    let is_local_non_parameter = self
                        .local_bindings
                        .iter()
                        .rev()
                        .find(|binding| binding.name_text == name)
                        .is_some_and(|binding| !binding.is_parameter);
                    if is_local_non_parameter {
                        self.record_diagnostic(
                            TypeRefusalKind::BorrowTarget,
                            self.ast.expressions.source_span(expression),
                            Some(return_type),
                            None,
                            format!("cannot return a borrow of local `{name}` because its storage ends when this machine returns"),
                        );
                    }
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
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }

    pub(super) fn peel_layout_storage_type_ref(
        &self,
        mut type_ref: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        for _ in 0..8 {
            if !type_ref.is_valid() {
                break;
            }
            match self.ast.type_references.type_reference(type_ref) {
                TypeReferenceNode::Constrained { base_type, .. } => type_ref = *base_type,
                TypeReferenceNode::Generic { arguments, .. }
                    if self
                        .resolved
                        .type_symbol(self.dense_index, type_ref)
                        .and_then(|sym| self.resolved.intrinsic(sym.raw()))
                        == Some(IntrinsicDeclaration::LayoutStorage) =>
                {
                    if let Some(&inner) = self
                        .ast
                        .type_references
                        .type_reference_handles(*arguments)
                        .first()
                    {
                        type_ref = inner;
                    } else {
                        break;
                    }
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => break,
            }
        }
        type_ref
    }

    pub(super) fn data_field_type_ref_and_lifetime_map(
        &self,
        carrier_ref: TypeReferenceHandle,
    ) -> Option<(ItemHandle, Vec<(String, LifetimeBinding)>)> {
        let unwrapped = self.peel_layout_storage_type_ref(carrier_ref);
        let TypeReferenceNode::Generic {
            lifetime_arguments, ..
        } = self.ast.type_references.type_reference(unwrapped)
        else {
            return None;
        };
        if lifetime_arguments.is_empty() {
            return None;
        }
        let owner_sym = self.resolved.type_symbol(self.dense_index, unwrapped)?;
        let data_item = self.root_handle(owner_sym)?;
        let Item::Data(data_def) = self.ast.items.item(data_item) else {
            return None;
        };
        let mut map = Vec::new();
        for (lt_param, lt_arg) in data_def
            .lifetime_parameters
            .iter()
            .zip(lifetime_arguments.iter())
        {
            if let Some(binding) = self.lifetime_binding(lt_arg.as_str(self.ast)) {
                map.push((lt_param.as_str(self.ast).to_owned(), binding));
            }
        }
        (!map.is_empty()).then_some((data_item, map))
    }

    pub(super) fn expression_reference_lifetime(
        &self,
        expression: ExpressionHandle,
    ) -> Option<LifetimeBinding> {
        if !expression.is_valid() {
            return None;
        }
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Name { members, .. } => {
                let ident = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()?;
                let name = ident.as_str(self.ast);
                self.state_parameter_lifetimes
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| *binding_name == name)
                    .and_then(|(_, lt)| *lt)
            }
            ExpressionNode::Member(member_handle) => {
                let member = self.ast.expressions.member(*member_handle);
                let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(member.receiver)
                else {
                    return None;
                };
                let ident = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()?;
                let obj_name = ident.as_str(self.ast);
                let obj_type_ref = self
                    .state_binding_type_refs
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| *binding_name == obj_name)
                    .map(|(_, tr)| *tr)?;
                let (data_item, lt_map) =
                    self.data_field_type_ref_and_lifetime_map(obj_type_ref)?;
                let Item::Data(data_def) = self.ast.items.item(data_item) else {
                    return None;
                };
                let field_name = member.member.as_str(self.ast);
                let field_type_ref = self
                    .ast
                    .items
                    .data_members(data_def.members)
                    .iter()
                    .find_map(|member| match member {
                        DataMember::Field(field) if field.name.as_str(self.ast) == field_name => {
                            Some(field.type_reference)
                        }
                        DataMember::Field(_) | DataMember::Variant(_) | DataMember::Retired(_) => {
                            None
                        }
                    })?;
                let field_unwrapped = self.peel_layout_storage_type_ref(field_type_ref);
                if let TypeReferenceNode::Reference {
                    lifetime: Some(field_lt),
                    ..
                } = self.ast.type_references.type_reference(field_unwrapped)
                {
                    let lt_name = field_lt.as_str(self.ast);
                    lt_map
                        .iter()
                        .find(|(param, _)| param == lt_name)
                        .map(|(_, binding)| *binding)
                } else {
                    None
                }
            }
            ExpressionNode::Cast(cast_handle)
                if matches!(
                    self.ast.expressions.cast(*cast_handle).form,
                    language_core::cast_form::CastForm::Entry(_)
                ) =>
            {
                self.expression_reference_lifetime(self.ast.expressions.cast(*cast_handle).value)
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
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    pub(super) fn check_struct_literal_field_lifetimes(
        &mut self,
        expression: ExpressionHandle,
        expected_type_ref: TypeReferenceHandle,
        expected_type: TypeId,
    ) {
        if !expression.is_valid() || !expected_type_ref.is_valid() {
            return;
        }
        let ExpressionNode::StructLiteral(struct_literal_handle) =
            self.ast.expressions.expression(expression)
        else {
            return;
        };
        let struct_literal = self.ast.expressions.struct_literal(*struct_literal_handle);
        let Some((data_item, lt_map)) =
            self.data_field_type_ref_and_lifetime_map(expected_type_ref)
        else {
            return;
        };
        let Item::Data(data_def) = self.ast.items.item(data_item) else {
            return;
        };
        let fields = self.ast.expressions.struct_fields(struct_literal.fields);
        let data_members = self.ast.items.data_members(data_def.members);
        for field in fields {
            let field_name = field.name.as_str(self.ast);
            let Some(field_type_ref) = data_members.iter().find_map(|member| match member {
                DataMember::Field(field) if field.name.as_str(self.ast) == field_name => {
                    Some(field.type_reference)
                }
                DataMember::Field(_) | DataMember::Variant(_) | DataMember::Retired(_) => None,
            }) else {
                continue;
            };
            let field_unwrapped = self.peel_layout_storage_type_ref(field_type_ref);
            let TypeReferenceNode::Reference {
                lifetime: Some(field_lt),
                ..
            } = self.ast.type_references.type_reference(field_unwrapped)
            else {
                continue;
            };
            let lt_name = field_lt.as_str(self.ast);
            let Some(expected_lt) = lt_map
                .iter()
                .find(|(param, _)| param == lt_name)
                .map(|(_, binding)| *binding)
            else {
                continue;
            };
            let Some(actual_lt) = self.expression_reference_lifetime(field.value) else {
                continue;
            };
            if let (LifetimeBinding::Parameter(exp_idx), LifetimeBinding::Parameter(act_idx)) =
                (expected_lt, actual_lt)
                && exp_idx != act_idx
            {
                let reason = self.receiving.describe(
                    "this view is of the region of another lifetime of the machine than the field it initializes names: nothing relates two lifetimes of one machine".to_owned(),
                );
                self.record_diagnostic(
                    TypeRefusalKind::InvalidLifetimeArgument,
                    self.ast.expressions.source_span(field.value),
                    Some(expected_type),
                    None,
                    reason,
                );
            }
        }
    }
}
