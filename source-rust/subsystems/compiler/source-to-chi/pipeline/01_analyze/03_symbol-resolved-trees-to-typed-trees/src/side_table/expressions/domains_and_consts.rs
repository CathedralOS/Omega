// Domain carrier checks, truth typing, and affine const-expression helpers.

use super::*;
use syntax_trees::expression::{TableBinaryExpression, TableUnaryExpression};

impl<'input> SideTableTyper<'input> {
    pub(super) fn is_intrinsic_truth(node: &ExpressionNode) -> bool {
        matches!(
            node,
            ExpressionNode::Boolean(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Unary(TableUnaryExpression {
                    operator: UnaryOperator::LogicalNot,
                    ..
                })
                | ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::And | BinaryOperator::Or,
                    ..
                })
        )
    }

    // A block forwards its tail's result. Follow only that path, never
    // a comparison in a statement or in an argument to a user operator.
    pub(super) fn arm_result_path(
        ast: &SyntaxTrees,
        root: ExpressionHandle,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        std::iter::successors(Some(root), move |&current| {
            let ExpressionNode::Block(block) = ast.expressions.expression(current) else {
                return None;
            };
            ast.expressions
                .contains_expression(block.tail)
                .then_some(block.tail)
        })
        .take(ast.expressions.expression_count())
    }

    pub(super) fn fresh_truth_arm(&self, value: ExpressionHandle) -> bool {
        Self::arm_result_path(self.ast, value)
            .last()
            .is_some_and(|tail| {
                Self::is_intrinsic_truth(self.ast.expressions.expression(tail))
                    || self.last_builtin_truth_comparison == Some(tail)
            })
    }

    pub(super) fn truth_type(&self, expected: Option<TypeId>) -> TypeId {
        expected
            .filter(|&ty| self.is_boolean_carrier(ty))
            .unwrap_or(TypeId::BOOL)
    }

    pub(super) fn select_imported_domain(
        &mut self,
        handle: ExpressionHandle,
        members: &[syntax_trees::identifier::Identifier],
        subject: TypeId,
    ) -> Option<SymbolId> {
        let resolved = self.resolved.expression_symbol(self.dense_index, handle)?;
        let [member] = members else {
            return Some(resolved);
        };
        let Some((_, name)) = member
            .as_str(self.ast)
            .strip_prefix('|')
            .and_then(|path| path.split_once("|::"))
        else {
            return Some(resolved);
        };
        if name.contains("::") {
            return Some(resolved);
        }
        let carrier = self.typed.type_pool.peel_references(subject);
        let Some(original) = self.domain_definition(resolved) else {
            return Some(resolved);
        };
        let source = original.name.source_span().source_id;
        let matches = {
            let mut candidates = self
                .domains_by_source
                .symbols_in(source.0)
                .filter(|&symbol| {
                    self.resolved.domain_named(symbol.raw(), name)
                        && self.domain_carrier_types.get(symbol.raw()) == Some(&carrier)
                });
            (candidates.next(), candidates.next())
        };
        if let (Some(selected), None) = matches
            && let Some(slot) = self.dense_index.expression_slot(handle)
        {
            self.write_carrier_domain(slot, selected.raw());
            return Some(selected);
        }
        Some(resolved)
    }

    /// A proof clause, executable test and annotation must agree on
    /// the selected domain's carrier, including generic arguments.
    pub(super) fn check_domain_carrier(
        &mut self,
        domain: SymbolId,
        arguments: arena::HandleSpan<TypeReferenceHandle>,
        actual: TypeId,
        span: SourceSpan,
        value: Option<ExpressionHandle>,
        imported: Option<&syntax_trees::identifier::Identifier>,
    ) {
        let carrier = self.typed.type_pool.peel_references(actual);
        let carrier = self
            .unwrap_layout_storage_value_type(carrier)
            .unwrap_or(carrier);
        let domain_short_name = imported
            .map(|member| member.as_str(self.ast).to_owned())
            .or_else(|| {
                self.domain_definition(domain).map(|def| {
                    let full = def.name.as_str(self.ast);
                    full.rsplit("::").next().unwrap_or(full).to_owned()
                })
            });
        // Carrier-generic domains (`domain<T> T::NonZero requires |integer|::is_integer::<T>() && ...`):
        // check carrier-family eligibility before the value predicate (and before
        // `domain_carrier_types`, which may omit open generic type parameters).
        if let Some(domain_def) = self.domain_definition(domain)
            && self.domain_carrier_type_param(domain_def).is_some()
        {
            if let Some(required_family) = self.domain_carrier_integer_family(domain_def) {
                let name = domain_short_name.as_deref().unwrap_or("domain");
                if self.is_generic_parameter_type(carrier) {
                    let carrier_sym = self.typed.type_pool.row(carrier).map(|row| row.data_first);
                    let established = carrier_sym.is_some_and(|sym| {
                        self.active_carrier_families
                            .iter()
                            .any(|&(param_sym, fam)| {
                                param_sym == sym
                                    && Self::carrier_family_satisfies(fam, required_family)
                            })
                    });
                    if !established {
                        self.record_diagnostic(
                            TypeRefusalKind::DomainConstraint,
                            span,
                            None,
                            Some(actual),
                            format!(
                                "declaration does not establish admission requirement of domain `{name}`"
                            ),
                        );
                    }
                } else if !self.carrier_matches_integer_family(carrier, required_family) {
                    self.record_diagnostic(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        None,
                        Some(actual),
                        format!(
                            "domain `{name}` requires an eligible integer carrier: an ineligible carrier application is rejected, not an empty domain"
                        ),
                    );
                }
            }
            return;
        }
        let Some(&required) = self.domain_carrier_types.get(domain.raw()) else {
            return;
        };
        // Width-indexed integer domains (`domain<const N: u64> u<N>::Tag`,
        // `domain<const N: u64, const Limit: u64> u<N>::Bound<Limit>`): match
        // any same-signedness fixed-width or width-parameterized integer carrier
        // without binding explicit domain arguments onto the carrier width `N`.
        if let Some(required_signed) = self.is_generic_width_integer(required) {
            let compatible = self.is_generic_parameter_type(carrier)
                || self.is_generic_width_integer(carrier) == Some(required_signed)
                || self.typed.type_pool.row(carrier).is_some_and(|row| {
                    row.kind == TypeKind::Int
                        && row.data_first == required_signed
                        && row.data_second > 0
                });
            if !compatible {
                let message = if let (Some(name), Some(actual_desc)) = (
                    domain_short_name.as_deref(),
                    self.type_description(carrier, 0, None),
                ) {
                    format!("domain `{name}` does not apply to type `{actual_desc}`")
                } else {
                    self.refusal_message(
                        TypeRefusalKind::TypeMismatch,
                        Some(required),
                        Some(actual),
                        refusals::Destination::DomainMembership,
                        value,
                    )
                };
                self.record_diagnostic(
                    TypeRefusalKind::TypeMismatch,
                    span,
                    Some(required),
                    Some(actual),
                    message,
                );
            }
            return;
        }
        // Domain parameters and the caller's parameters have distinct
        // symbols. Compare the applied carrier, not the open declaration.
        let required = if arguments.is_empty() {
            required
        } else {
            let mut types = Vec::with_capacity(arguments.len());
            for &argument in self.ast.type_references.type_reference_handles(arguments) {
                types.push(
                    self.lower_type_reference(argument, span)
                        .map_or(0, TypeId::raw),
                );
            }
            let bindings: Vec<(u32, TypeId)> = if let Some(index_syms) =
                self.domain_index_param_symbols.get(domain.raw())
            {
                index_syms
                    .iter()
                    .zip(types.iter())
                    .filter_map(|(&param_sym, &arg_raw)| Some((param_sym?, TypeId::new(arg_raw)?)))
                    .collect()
            } else {
                generic_bindings_for_owner(&self.generic_params, domain.raw(), &types)
            };
            substitute_type(&mut self.typed.type_pool, required, &bindings)
        };
        let carrier_matches = self
            .typed
            .type_pool
            .unify_types(required, carrier)
            .is_some()
            || self.generic_carrier_matches(required, carrier, 0);
        if !self.is_generic_parameter_type(carrier) && !carrier_matches {
            let mut message = self.refusal_message(
                TypeRefusalKind::TypeMismatch,
                Some(required),
                Some(actual),
                refusals::Destination::DomainMembership,
                value,
            );
            if let Some(member) = imported
                && member.as_str(self.ast).starts_with('|')
                && let Some(actual) = self.type_description(carrier, 0, None)
            {
                message = format!(
                    "domain `{}` does not apply to type `{actual}`",
                    member.as_str(self.ast)
                );
            }
            self.record_diagnostic(
                TypeRefusalKind::TypeMismatch,
                span,
                Some(required),
                Some(actual),
                message,
            );
        }
    }

    /// Matches a generic domain's declared carrier (e.g. `Region<AddressSpace, Access, Fill, base, length>`)
    /// against an applied carrier (e.g. `Region<Virtual, ReadWrite, ZeroFilled, base, length>`),
    /// accepting only `GenericParam` slots in `required` as wildcards while requiring all concrete
    /// arguments and the nominal owner to match exactly.
    pub(super) fn generic_carrier_matches(
        &self,
        required: TypeId,
        actual: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        if self.is_generic_parameter_type(required)
            || self.typed.type_pool.unify_types(required, actual).is_some()
        {
            return true;
        }
        let (Some(req_row), Some(act_row)) = (
            self.typed.type_pool.row(required),
            self.typed.type_pool.row(actual),
        ) else {
            return false;
        };
        if req_row.kind != TypeKind::GenericInstance
            || act_row.kind != TypeKind::GenericInstance
            || req_row.data_first != act_row.data_first
            || req_row.data_third != act_row.data_third
        {
            return false;
        }
        let req_arguments = self
            .typed
            .type_pool
            .arguments_slice(req_row.data_second, req_row.data_third);
        let act_arguments = self
            .typed
            .type_pool
            .arguments_slice(act_row.data_second, act_row.data_third);
        req_arguments
            .iter()
            .zip(act_arguments.iter())
            .all(
                |(&req_raw, &act_raw)| match (TypeId::new(req_raw), TypeId::new(act_raw)) {
                    (Some(req_arg), Some(act_arg)) => {
                        self.generic_carrier_matches(req_arg, act_arg, depth + 1)
                    }
                    _ => false,
                },
            )
    }

    pub(super) fn byte_literal_destination(&self, type_id: TypeId) -> bool {
        self.is_shared_u8_slice(type_id)
            || self.typed.type_pool.row(type_id).is_some_and(|row| {
                row.kind == TypeKind::Array && TypeId::new(row.data_first) == Some(TypeId::U8)
            })
    }

    /// A short domain name can be overloaded on structural carriers which
    /// have no owner symbol. Compare their checked types, including extents.
    pub(super) fn has_domain_on_carrier(&self, name: &str, carrier: TypeId) -> bool {
        let pool = &self.typed.type_pool;
        let carrier = pool.peel_references(carrier);
        let owner = pool.row(carrier).and_then(|row| {
            matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance).then_some(row.data_first)
        });
        self.all_domain_items.iter().any(|&item| {
            let Item::Domain(domain) = self.ast.items.item(item) else {
                return false;
            };
            let declared = domain.name.as_str(self.ast);
            if declared.rsplit("::").next() != Some(name) {
                return false;
            }
            if domain.target_type.is_valid() {
                if self
                    .dense_index
                    .type_reference_slot(domain.target_type)
                    .and_then(|slot| self.read_type_reference_type(slot))
                    == Some(carrier)
                {
                    return true;
                }
                return owner.is_some_and(|symbol| {
                    self.resolved
                        .type_symbol(self.dense_index, domain.target_type)
                        .map(SymbolId::raw)
                        == Some(symbol)
                });
            }
            owner
                .and_then(|symbol| self.data_names.get(symbol).copied())
                .is_some_and(|owner| declared.split("::").next() == Some(owner))
        })
    }

    pub(super) fn type_expression_with_expected(
        &mut self,
        expression: ExpressionHandle,
        expected_type: Option<TypeId>,
    ) -> Option<TypeId> {
        self.type_at_destination(expression, expected_type, Destination::Value)
    }

    pub(super) fn type_at_destination(
        &mut self,
        expression: ExpressionHandle,
        expected_type: Option<TypeId>,
        destination: Destination,
    ) -> Option<TypeId> {
        let actual_type =
            self.type_expression_in_context(expression, expected_type, destination)?;
        let Some(expected) = expected_type else {
            return Some(actual_type);
        };
        self.apply_at_destination(expression, expected, actual_type, destination)
    }

    pub(super) fn apply_expected_type(
        &mut self,
        expression: ExpressionHandle,
        expected: TypeId,
        actual: TypeId,
    ) -> Option<TypeId> {
        self.apply_at_destination(expression, expected, actual, Destination::Value)
    }

    pub(super) fn instantiate_conformance_identity(
        &self,
        type_id: TypeId,
    ) -> Option<(
        u32,
        Vec<TypeId>,
        &[(std::sync::Arc<str>, ConformanceMemberIdentity)],
    )> {
        let pool = &self.typed.type_pool;
        let row = pool.row(type_id)?;
        if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
            return None;
        }
        let identity = self.conformance_identities.get(row.data_first)?;
        let raw_arguments: &[u32] = if row.kind == TypeKind::GenericInstance {
            pool.arguments_slice(row.data_second, row.data_third)
        } else {
            &[]
        };
        let resolve_arg = |arg: TypeId| -> TypeId {
            let Some(arg_row) = pool.row(arg) else {
                return arg;
            };
            if arg_row.kind == TypeKind::GenericParam {
                if let Some(param_position) = identity
                    .type_param_symbols
                    .iter()
                    .position(|&sym| sym != 0 && sym == arg_row.data_first)
                    && let Some(&raw) = raw_arguments.get(param_position)
                    && let Some(ty) = TypeId::new(raw)
                {
                    return ty;
                }
                if let Some(&raw) = raw_arguments.get(arg_row.data_second as usize)
                    && let Some(ty) = TypeId::new(raw)
                {
                    return ty;
                }
            }
            arg
        };
        let substituted_arguments: Vec<TypeId> = identity
            .argument_types
            .iter()
            .map(|&arg| resolve_arg(arg))
            .collect();
        Some((
            identity.trait_symbol,
            substituted_arguments,
            &identity.members,
        ))
    }

    pub(super) fn parse_affine_const_expr(
        &self,
        expression: ExpressionHandle,
        depth: usize,
    ) -> Option<super::AffineLinearExpr> {
        use syntax_trees::expression::BinaryOperator;
        if !expression.is_valid() || depth > 16 {
            return None;
        }
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Integer(literal) => {
                let value = literal.value_bignum()?;
                Some(super::AffineLinearExpr::from_const(i128::from(
                    value.to_u64()?,
                )))
            }
            ExpressionNode::Name {
                members,
                application: None,
            } => {
                let [ident] = self.ast.expressions.identifier_path_members(*members) else {
                    return None;
                };
                let name = ident.as_str(self.ast);
                if let Some(active) =
                    self.active_generic_params.iter().rev().find(|param| {
                        param.param_name.as_ref() == name && param.const_type.is_some()
                    })
                {
                    return Some(super::AffineLinearExpr::from_var(
                        active.owner_symbol,
                        active.param_index,
                    ));
                }
                if let Some(sym) = self
                    .resolved
                    .expression_symbol(self.dense_index, expression)
                    && let Some(const_value) = self
                        .const_values_by_symbol
                        .get(sym.raw().saturating_sub(1) as usize)
                        .copied()
                        .flatten()
                {
                    return Some(super::AffineLinearExpr::from_const(const_value as i128));
                }
                None
            }
            ExpressionNode::Binary(binary) => {
                let left = self.parse_affine_const_expr(binary.left, depth + 1)?;
                let right = self.parse_affine_const_expr(binary.right, depth + 1)?;
                match binary.operator {
                    BinaryOperator::Add => left.add(&right),
                    BinaryOperator::Subtract => left.sub(&right),
                    BinaryOperator::Multiply => {
                        if left.terms.is_empty() {
                            right.scale(left.constant)
                        } else if right.terms.is_empty() {
                            left.scale(right.constant)
                        } else {
                            None
                        }
                    }
                    BinaryOperator::Divide
                    | BinaryOperator::Modulo
                    | BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOr
                    | BinaryOperator::BitwiseXor
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight
                    | BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
                    | BinaryOperator::And
                    | BinaryOperator::Or => None,
                }
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name {
                application: Some(_),
                ..
            }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }

    pub(super) fn const_type_to_affine(&self, type_id: TypeId) -> Option<super::AffineLinearExpr> {
        let row = self.typed.type_pool.row(type_id)?;
        match row.kind {
            TypeKind::ConstInteger => {
                let const_value = self.typed.type_pool.const_u64_value(type_id)?;
                Some(super::AffineLinearExpr::from_const(const_value as i128))
            }
            TypeKind::GenericParam => {
                let parameter_symbol = row.data_first;
                let parameter_index = row.data_second;
                // Only active enclosing `const` parameters are rigid variables; unbound callee
                // generic parameters during inference remain unifiable.
                let active = self.active_generic_params.iter().rev().find(|active| {
                    active.const_type.is_some()
                        && active.param_index == parameter_index
                        && (active.param_symbol.map(SymbolId::raw) == Some(parameter_symbol)
                            || active.owner_symbol == parameter_symbol)
                })?;
                Some(super::AffineLinearExpr::from_var(
                    active.owner_symbol,
                    active.param_index,
                ))
            }
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Data
            | TypeKind::GenericInstance
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::Tuple
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ClassifiedScalar => None,
        }
    }
    // Compare the resulting conformance value, including the application of
    // any machine declared by the constructor itself.
    // implementation is already a nominal identity, including its arguments.
    pub(super) fn const_arguments_compatible(&self, expected: TypeId, actual: TypeId) -> bool {
        let pool = &self.typed.type_pool;
        match (pool.kind(expected), pool.kind(actual)) {
            (None, _) | (_, None) => false,
            (Some(TypeKind::ConstInteger), Some(TypeKind::ConstInteger)) => expected == actual,
            _ if self.implementation_argument(expected) || self.implementation_argument(actual) => {
                if expected == actual {
                    true
                } else if let (Some(expected_identity), Some(actual_identity)) = (
                    self.instantiate_conformance_identity(expected),
                    self.instantiate_conformance_identity(actual),
                ) {
                    // The interned applications differ. An inline member is specialized
                    // by that application, even when its declaration ordinal is the same.
                    expected_identity == actual_identity
                        && expected_identity.2.iter().all(|(_, member)| match member {
                            ConformanceMemberIdentity::OwnMember(..) => false,
                            ConformanceMemberIdentity::Selected(_)
                            | ConformanceMemberIdentity::TraitDefault { .. } => true,
                        })
                } else {
                    false
                }
            }
            _ => {
                if let (Some(exp_lin), Some(act_lin)) = (
                    self.const_type_to_affine(expected),
                    self.const_type_to_affine(actual),
                ) {
                    return exp_lin
                        .sub(&act_lin)
                        .is_some_and(|diff| diff.is_zero_modulo(&self.active_const_equations));
                }
                true
            }
        }
    }

    pub(super) fn implementation_argument(&self, argument: TypeId) -> bool {
        self.typed.type_pool.row(argument).is_some_and(|row| {
            matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                && self.conformance_owners.contains(&row.data_first)
        })
    }

    pub(super) fn refuse_implicit_read(
        &mut self,
        expression: ExpressionHandle,
        actual: TypeId,
        expected: TypeId,
    ) -> bool {
        let pool = &self.typed.type_pool;
        let Some(actual_row) = pool.row(actual) else {
            return false;
        };
        if actual_row.kind != TypeKind::Reference
            || pool.kind(expected) == Some(TypeKind::Reference)
            || pool.peel_references(actual) != expected
        {
            return false;
        }
        let message = if actual_row.data_second == REFERENCE_ACCESS_SHARED
            && self
                .type_multiplicity(expected, 0)
                .is_some_and(|multiplicity| {
                    multiplicity != language_core::Multiplicity::Unrestricted
                }) {
            "cannot move a non-copyable value out of non-mutable borrowed storage".into()
        } else {
            "this value is a reference. Omega never inserts a dereference. Use `$` to read the referenced value (TypeMismatch)".into()
        };
        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            self.ast.expressions.source_span(expression),
            Some(expected),
            Some(actual),
            message,
        );
        true
    }

    // A binary peer can supply the first concrete destination only after
    // the entire match has been typed. Land each normal predecessor too.
    pub(super) fn land_numeric_arms(&mut self, expression: ExpressionHandle, expected: TypeId) {
        use syntax_trees::expression::BinaryOperator;
        let ast = self.ast;
        let mut land = |value: ExpressionHandle| {
            if let Some(actual) = self
                .dense_index
                .expression_slot(value)
                .and_then(|slot| self.read_expression_type(slot))
            {
                self.apply_expected_type(value, expected, actual);
            }
        };
        match ast.expressions.expression(expression) {
            ExpressionNode::Match(branch) => {
                for arm in ast.expressions.match_arms(branch.arms) {
                    land(arm.value);
                }
            }
            ExpressionNode::Block(block) if block.tail.is_valid() => land(block.tail),
            // Both sides of a bitwise join share one carrier. Unlike exact
            // arithmetic, this has no intermediate rational rounding boundary.
            ExpressionNode::Binary(binary)
                if matches!(
                    binary.operator,
                    BinaryOperator::BitwiseOr
                        | BinaryOperator::BitwiseAnd
                        | BinaryOperator::BitwiseXor
                ) =>
            {
                land(binary.left);
                land(binary.right);
            }
            ExpressionNode::Block(_)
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
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }

    pub(super) fn is_exact_integer_float_literal(&self, expression: ExpressionHandle) -> bool {
        let ExpressionNode::Float(spelling) = self.ast.expressions.expression(expression) else {
            return false;
        };
        let Some(literal) = spelling.literal(self.ast) else {
            return false;
        };
        if literal.landing().is_some() {
            return false;
        }
        let text = literal.text();
        let (mantissa, exponent_text) = match text.find(['e', 'E']) {
            Some(index) => (&text[..index], Some(&text[index + 1..])),
            None => (text, None),
        };
        let exponent: i64 = match exponent_text {
            Some(exp) => {
                let cleaned: String = exp.chars().filter(|character| *character != '_').collect();
                let Ok(value) = cleaned.parse::<i64>() else {
                    return false;
                };
                value
            }
            None => 0,
        };
        let mantissa_unsigned = mantissa.trim_start_matches(['+', '-']);
        let (int_part, frac_part) = match mantissa_unsigned.split_once('.') {
            Some((whole, frac)) => (whole, frac),
            None => (mantissa_unsigned, ""),
        };
        let mut digits = Vec::new();
        for byte in int_part.bytes().chain(frac_part.bytes()) {
            if byte == b'_' {
                continue;
            }
            if !byte.is_ascii_digit() {
                return false;
            }
            digits.push(byte);
        }
        let frac_len = frac_part.bytes().filter(|byte| *byte != b'_').count() as i64;
        let fractional_digits = frac_len - exponent;
        if fractional_digits <= 0 {
            return true;
        }
        let tail_start = digits.len().saturating_sub(fractional_digits as usize);
        digits[tail_start..].iter().all(|byte| *byte == b'0')
    }
}
