// We propagate expected types into expressions, record destination coercions, infer external locator widths, and type every expression node into the additive side-table.

use super::*;
use syntax_trees::expression::{TableBinaryExpression, TableUnaryExpression};

impl<'input> SideTableTyper<'input> {
    // Comparisons need operator resolution first. A declared operator fixes its result.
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
    fn arm_result_path(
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

    fn fresh_truth_arm(&self, value: ExpressionHandle) -> bool {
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

    fn select_imported_domain(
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
        let mut candidates = self
            .domains_by_source
            .get(source.0)
            .into_iter()
            .flatten()
            .filter_map(|&symbol| {
                (self.resolved.domain_named(symbol.raw(), name)
                    && self.domain_carrier_types.get(symbol.raw()) == Some(&carrier))
                .then_some(symbol)
            });
        if let Some(selected) = candidates.next()
            && candidates.next().is_none()
            && let Some(slot) = self.dense_index.expression_slot(handle)
        {
            self.typed.bind_carrier_domain(slot, selected.raw());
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
    fn generic_carrier_matches(&self, required: TypeId, actual: TypeId, depth: u8) -> bool {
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
        let req_args = self
            .typed
            .type_pool
            .arguments_slice(req_row.data_second, req_row.data_third);
        let act_args = self
            .typed
            .type_pool
            .arguments_slice(act_row.data_second, act_row.data_third);
        req_args
            .iter()
            .zip(act_args.iter())
            .all(
                |(&req_raw, &act_raw)| match (TypeId::new(req_raw), TypeId::new(act_raw)) {
                    (Some(req_arg), Some(act_arg)) => {
                        self.generic_carrier_matches(req_arg, act_arg, depth + 1)
                    }
                    _ => false,
                },
            )
    }

    fn byte_literal_destination(&self, ty: TypeId) -> bool {
        self.is_shared_u8_slice(ty)
            || self.typed.type_pool.row(ty).is_some_and(|row| {
                row.kind == TypeKind::Array && TypeId::new(row.data_first) == Some(TypeId::U8)
            })
    }

    /// A short domain name can be overloaded on structural carriers which
    /// have no owner symbol. Compare their checked types, including extents.
    fn has_domain_on_carrier(&self, name: &str, carrier: TypeId) -> bool {
        let pool = &self.typed.type_pool;
        let carrier = pool.peel_references(carrier);
        let owner = pool.row(carrier).and_then(|row| {
            matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance).then_some(row.data_first)
        });
        self.ast.roots.items.iter().any(|&item| {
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
                    .and_then(|slot| self.typed.type_reference_type(slot))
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
    ) -> Option<(u32, Vec<TypeId>, &[(String, ConformanceMemberIdentity)])> {
        let pool = &self.typed.type_pool;
        let row = pool.row(type_id)?;
        if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
            return None;
        }
        let identity = self.conformance_identities.get(row.data_first)?;
        let raw_args: &[u32] = if row.kind == TypeKind::GenericInstance {
            pool.arguments_slice(row.data_second, row.data_third)
        } else {
            &[]
        };
        let resolve_arg = |arg: TypeId| -> TypeId {
            let Some(arg_row) = pool.row(arg) else {
                return arg;
            };
            if arg_row.kind == TypeKind::GenericParam {
                if let Some(pos) = identity
                    .type_param_symbols
                    .iter()
                    .position(|&sym| sym != 0 && sym == arg_row.data_first)
                    && let Some(&raw) = raw_args.get(pos)
                    && let Some(ty) = TypeId::new(raw)
                {
                    return ty;
                }
                if let Some(&raw) = raw_args.get(arg_row.data_second as usize)
                    && let Some(ty) = TypeId::new(raw)
                {
                    return ty;
                }
            }
            arg
        };
        let substituted_args: Vec<TypeId> = identity
            .argument_types
            .iter()
            .map(|&arg| resolve_arg(arg))
            .collect();
        Some((identity.trait_symbol, substituted_args, &identity.members))
    }

    pub(super) fn parse_affine_const_expr(
        &self,
        expr: ExpressionHandle,
        depth: usize,
    ) -> Option<super::AffineLinearExpr> {
        use syntax_trees::expression::BinaryOperator;
        if !expr.is_valid() || depth > 16 {
            return None;
        }
        match self.ast.expressions.expression(expr) {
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
                if let Some(active) = self
                    .active_generic_params
                    .iter()
                    .rev()
                    .find(|param| param.param_name == name && param.const_type.is_some())
                {
                    return Some(super::AffineLinearExpr::from_var(
                        active.owner_symbol,
                        active.param_index,
                    ));
                }
                if let Some(sym) = self.resolved.expression_symbol(self.dense_index, expr)
                    && let Some(val) = self
                        .const_values_by_symbol
                        .get(sym.raw().saturating_sub(1) as usize)
                        .copied()
                        .flatten()
                {
                    return Some(super::AffineLinearExpr::from_const(val as i128));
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

    pub(super) fn const_type_to_affine(&self, ty: TypeId) -> Option<super::AffineLinearExpr> {
        let row = self.typed.type_pool.row(ty)?;
        match row.kind {
            TypeKind::ConstInteger => {
                let val = self.typed.type_pool.const_u64_value(ty)?;
                Some(super::AffineLinearExpr::from_const(val as i128))
            }
            TypeKind::GenericParam => {
                let param_sym = row.data_first;
                let param_index = row.data_second;
                // Only active enclosing `const` parameters are rigid variables; unbound callee
                // generic parameters during inference remain unifiable.
                let active = self.active_generic_params.iter().rev().find(|active| {
                    active.const_type.is_some()
                        && active.param_index == param_index
                        && (active.param_symbol.map(SymbolId::raw) == Some(param_sym)
                            || active.owner_symbol == param_sym)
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
            | TypeKind::PolicyInteger => None,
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
                .is_some_and(|m| m != language_core::Multiplicity::Unrestricted)
        {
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
    fn land_numeric_arms(&mut self, expression: ExpressionHandle, expected: TypeId) {
        use syntax_trees::expression::BinaryOperator;
        let ast = self.ast;
        let mut land = |value: ExpressionHandle| {
            if let Some(actual) = self
                .dense_index
                .expression_slot(value)
                .and_then(|slot| self.typed.expression_type(slot))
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

    fn is_exact_integer_float_literal(&self, expression: ExpressionHandle) -> bool {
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
                let cleaned: String = exp.chars().filter(|ch| *ch != '_').collect();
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

    pub(super) fn apply_at_destination(
        &mut self,
        expression: ExpressionHandle,
        expected: TypeId,
        actual: TypeId,
        destination: Destination,
    ) -> Option<TypeId> {
        if expected == actual {
            if !self.receiving.machine.is_empty()
                && matches!(destination, Destination::Field { .. })
                && self.is_boundary_slot_expression(expression, actual, 0)
            {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    self.ast.expressions.source_span(expression),
                    Some(expected),
                    Some(actual),
                    "boundary slot view cannot be materialized in a runtime record; wrap it in an ordinary proxy conformance instead".into(),
                );
                return None;
            }
            return Some(expected);
        }
        let expression_slot = self.dense_index.expression_slot(expression);
        if self.is_never_type(actual) {
            if let Some(slot) = expression_slot {
                self.typed.record_coercion(CoercionEntry {
                    expression_slot: slot,
                    kind: CoercionKind::NeverToExpected,
                    source_type: actual,
                    target_type: expected,
                });
            }
            return Some(expected);
        }
        match (
            self.typed.type_pool.kind(expected),
            self.typed.type_pool.kind(actual),
        ) {
            // Only fresh truth results take a width here. A binding or a call
            // already has a carrier, even if its type is the default truth type.
            (Some(TypeKind::Bool | TypeKind::GenericInstance), Some(TypeKind::Bool))
                if actual == TypeId::BOOL
                    && self.is_boolean_carrier(expected)
                    && Self::is_intrinsic_truth(self.ast.expressions.expression(expression)) =>
            {
                if let Some(slot) = expression_slot {
                    let _ = self.typed.bind_expression_type(slot, expected);
                }
                return Some(expected);
            }
            (Some(TypeKind::GenericInstance), Some(TypeKind::GenericInstance))
                if self.is_open_boolean(expected) && self.is_open_boolean(actual) =>
            {
                // Distinct width binders cannot act as type wildcards.
                self.record_refusal(
                    TypeRefusalKind::TypeMismatch,
                    self.ast.expressions.source_span(expression),
                    Some(expected),
                    Some(actual),
                );
                return None;
            }
            (Some(TypeKind::Int), Some(TypeKind::UntypedInt)) => {
                if let Some(slot) = expression_slot {
                    let _ = self.typed.bind_expression_type(slot, expected);
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedIntMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                    self.land_numeric_arms(expression, expected);
                }
                return Some(expected);
            }
            (_, Some(TypeKind::UntypedInt))
                if self.is_generic_width_integer(expected).is_some() =>
            {
                if let Some(slot) = expression_slot {
                    let _ = self.typed.bind_expression_type(slot, expected);
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedIntMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                    self.land_numeric_arms(expression, expected);
                }
                return Some(expected);
            }
            (Some(TypeKind::Int), Some(TypeKind::UntypedFloat))
                if self.is_exact_integer_float_literal(expression) =>
            {
                if let Some(slot) = expression_slot {
                    let _ = self.typed.bind_expression_type(slot, expected);
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedIntMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                    self.land_numeric_arms(expression, expected);
                }
                return Some(expected);
            }
            (Some(TypeKind::UntypedFloat), Some(TypeKind::UntypedInt)) => {
                if let Some(slot) = expression_slot {
                    let _ = self.typed.bind_expression_type(slot, expected);
                }
                return Some(expected);
            }
            (Some(TypeKind::Float), Some(TypeKind::UntypedFloat | TypeKind::UntypedInt)) => {
                if let Some(slot) = expression_slot {
                    let _ = self.typed.bind_expression_type(slot, expected);
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedFloatMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                    self.land_numeric_arms(expression, expected);
                }
                return Some(expected);
            }
            _ => {}
        }

        // Read-only byte-pool string literal `"..."` coerces to `@[u8]` / `@'a [u8]` or `[u8; N]`.
        if actual == TypeId::STR && self.byte_literal_destination(expected) {
            if let Some(slot) = expression_slot {
                let _ = self.typed.bind_expression_type(slot, expected);
            }
            return Some(expected);
        }

        // Mutable-to-shared reference reborrow coercion, existential reference opening
        // (`@mutable T` -> `@mutable some S`), and shared auto-borrow of temporary values (`T` -> `@T`).
        if let (Some(expected_row), Some(actual_row)) = (
            self.typed.type_pool.row(expected),
            self.typed.type_pool.row(actual),
        ) {
            if expected_row.kind == TypeKind::Reference
                && actual_row.kind == TypeKind::Reference
                && expected_row.data_first == actual_row.data_first
                && expected_row.data_second == REFERENCE_ACCESS_SHARED
                && actual_row.data_second == REFERENCE_ACCESS_MUTABLE
            {
                if let Some(slot) = expression_slot {
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::MutableToSharedReference,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Reference
                && actual_row.kind == TypeKind::Reference
                && (expected_row.data_second == actual_row.data_second
                    || (expected_row.data_second == REFERENCE_ACCESS_SHARED
                        && actual_row.data_second == REFERENCE_ACCESS_MUTABLE))
                && let (Some(exp_inner), Some(act_inner)) = (
                    TypeId::new(expected_row.data_first),
                    TypeId::new(actual_row.data_first),
                )
                && ((self.is_generic_parameter_type(exp_inner)
                    && !self.is_rigid_active_generic_parameter(exp_inner))
                    || self.typed.type_pool.types_compatible(exp_inner, act_inner)
                    || self.same_atomic_carrier(exp_inner, act_inner)
                    || (self.typed.type_pool.row(exp_inner).is_some_and(|er| {
                        self.typed.type_pool.row(act_inner).is_some_and(|ar| {
                            er.kind == TypeKind::Array
                                && ar.kind == TypeKind::Array
                                && self.typed.type_pool.array_extent(exp_inner)
                                    == self.typed.type_pool.array_extent(act_inner)
                                && TypeId::new(er.data_first).is_some_and(|ee| {
                                    TypeId::new(ar.data_first).is_some_and(|ae| {
                                        self.typed.type_pool.types_compatible(ee, ae)
                                    })
                                })
                        })
                    })))
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Array
                && actual_row.kind == TypeKind::Array
                && self.typed.type_pool.array_extent(expected)
                    == self.typed.type_pool.array_extent(actual)
                && let (Some(exp_elem), Some(act_elem)) = (
                    TypeId::new(expected_row.data_first),
                    TypeId::new(actual_row.data_first),
                )
                && self.typed.type_pool.types_compatible(exp_elem, act_elem)
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Reference
                && expected_row.data_second == REFERENCE_ACCESS_SHARED
                && actual_row.kind != TypeKind::Reference
                && let Some(exp_inner) = TypeId::new(expected_row.data_first)
                && (self.typed.type_pool.types_compatible(exp_inner, actual)
                    || (self.is_generic_parameter_type(exp_inner)
                        && !self.is_rigid_active_generic_parameter(exp_inner)))
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Machine
                && actual_row.kind == TypeKind::Machine
                && self.types_compatible_with_generic_expected(expected, actual, 0)
            {
                return Some(expected);
            }
            let is_empty_untyped_array = actual_row.kind == TypeKind::Array
                && self.typed.type_pool.array_extent(actual) == FixedArrayExtent::Literal(0)
                && TypeId::new(actual_row.data_first) == Some(TypeId::UNIT);
            if expected_row.kind == TypeKind::Array
                && is_empty_untyped_array
                && self.typed.type_pool.array_extent(expected) == FixedArrayExtent::Literal(0)
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Slice
                && actual_row.kind == TypeKind::Array
                && (is_empty_untyped_array
                    || expected_row.data_first == actual_row.data_first
                    || match (
                        TypeId::new(expected_row.data_first),
                        TypeId::new(actual_row.data_first),
                    ) {
                        (Some(exp_elem), Some(act_elem)) => {
                            self.types_compatible_for_conformance(exp_elem, act_elem, 0)
                                || match (
                                    self.typed.type_pool.row(exp_elem),
                                    self.typed.type_pool.row(act_elem),
                                ) {
                                    (Some(er), Some(ar)) => {
                                        matches!(
                                            er.kind,
                                            TypeKind::Data | TypeKind::GenericInstance
                                        ) && matches!(
                                            ar.kind,
                                            TypeKind::Data | TypeKind::GenericInstance
                                        ) && er.data_first == ar.data_first
                                    }
                                    _ => false,
                                }
                        }
                        _ => false,
                    })
            {
                if let Some(slot) = expression_slot {
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::ArrayToSlice,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
        }

        // Fixed-array with const-parameter extent (e.g. `@[T; Count]`) accepts a concrete
        // fixed-array literal extent (e.g. `@[u8; 4]`) when element types are compatible;
        // and same-nominal generic data/sum types (e.g. `Vector<previous, previous_total>` ->
        // `Vector<N, Total>`) accept when reference access is compatible.
        let exp_peeled = self.typed.type_pool.peel_references(expected);
        let act_peeled = self.typed.type_pool.peel_references(actual);
        if exp_peeled != act_peeled
            && let (Some(exp_peeled_row), Some(act_peeled_row)) = (
                self.typed.type_pool.row(exp_peeled),
                self.typed.type_pool.row(act_peeled),
            )
        {
            if exp_peeled_row.kind == TypeKind::Array && act_peeled_row.kind == TypeKind::Array {
                let exp_extent = self.typed.type_pool.array_extent(exp_peeled);
                let act_extent = self.typed.type_pool.array_extent(act_peeled);
                let distinct_active_const_params = matches!(
                    (exp_extent, act_extent),
                    (
                        FixedArrayExtent::ConstParameter { symbol_slot: exp_sym },
                        FixedArrayExtent::ConstParameter { symbol_slot: act_sym }
                    ) if exp_sym != act_sym
                        && self.active_generic_params.iter().any(|param| {
                            param.is_const
                                && param.param_symbol.map(SymbolId::raw) == Some(exp_sym)
                        })
                        && self.active_generic_params.iter().any(|param| {
                            param.is_const
                                && param.param_symbol.map(SymbolId::raw) == Some(act_sym)
                        })
                );
                if !distinct_active_const_params
                    && (matches!(
                        exp_extent,
                        FixedArrayExtent::ConstParameter { .. }
                            | FixedArrayExtent::Expression { .. }
                    ) || matches!(
                        act_extent,
                        FixedArrayExtent::ConstParameter { .. }
                            | FixedArrayExtent::Expression { .. }
                    ))
                    && let (Some(exp_elem), Some(act_elem)) = (
                        TypeId::new(exp_peeled_row.data_first),
                        TypeId::new(act_peeled_row.data_first),
                    )
                    && (self.typed.type_pool.types_compatible(exp_elem, act_elem)
                        || self.is_generic_parameter_type(exp_elem))
                {
                    return Some(expected);
                }
            }
            if matches!(
                exp_peeled_row.kind,
                TypeKind::Data | TypeKind::GenericInstance
            ) && matches!(
                act_peeled_row.kind,
                TypeKind::Data | TypeKind::GenericInstance
            ) && exp_peeled_row.data_first == act_peeled_row.data_first
            {
                let args_compatible = match (exp_peeled_row.kind, act_peeled_row.kind) {
                    (TypeKind::GenericInstance, TypeKind::GenericInstance) => {
                        if exp_peeled_row.data_third != act_peeled_row.data_third {
                            false
                        } else {
                            let exp_args = self.typed.type_pool.arguments_slice(
                                exp_peeled_row.data_second,
                                exp_peeled_row.data_third,
                            );
                            let act_args = self.typed.type_pool.arguments_slice(
                                act_peeled_row.data_second,
                                act_peeled_row.data_third,
                            );
                            let owner_sym = exp_peeled_row.data_first;
                            exp_args.iter().zip(act_args.iter()).enumerate().all(
                                |(idx, (&e_raw, &a_raw))| match (
                                    TypeId::new(e_raw),
                                    TypeId::new(a_raw),
                                ) {
                                    (Some(e), Some(a)) => {
                                        let is_const_param =
                                            self.generic_params.iter().any(|entry| {
                                                entry.owner_symbol == owner_sym
                                                    && entry.param_index == idx as u32
                                                    && entry.is_const
                                            });
                                        if is_const_param {
                                            return self.const_arguments_compatible(e, a);
                                        }
                                        let const_int_compat = matches!(
                                            (
                                                self.typed.type_pool.kind(e),
                                                self.typed.type_pool.kind(a),
                                            ),
                                            (Some(TypeKind::ConstInteger), Some(TypeKind::Int))
                                                | (
                                                    Some(TypeKind::Int),
                                                    Some(TypeKind::ConstInteger),
                                                )
                                        );
                                        e == a
                                            || const_int_compat
                                            || self.is_generic_parameter_type(e)
                                            || self.is_generic_parameter_type(a)
                                            || self.types_compatible_for_conformance(e, a, 0)
                                    }
                                    _ => false,
                                },
                            )
                        }
                    }
                    // Sum variant without explicit type args (e.g. `Choice::Empty`) against `Choice<T>`.
                    _ => true,
                };
                let ref_access_ok = match (
                    self.typed.type_pool.row(expected),
                    self.typed.type_pool.row(actual),
                ) {
                    (Some(er), Some(ar))
                        if er.kind == TypeKind::Reference && ar.kind == TypeKind::Reference =>
                    {
                        er.data_second == ar.data_second
                            || (er.data_second == REFERENCE_ACCESS_SHARED
                                && ar.data_second == REFERENCE_ACCESS_MUTABLE)
                    }
                    (Some(er), Some(ar)) => {
                        er.kind != TypeKind::Reference && ar.kind != TypeKind::Reference
                    }
                    _ => false,
                };
                if args_compatible && ref_access_ok {
                    return Some(expected);
                }
            }
        }

        if actual == TypeId::UNTYPED_INT && self.is_generic_parameter_type(expected) {
            return Some(expected);
        }

        // `@[mutable] T` -> `@[mutable] Accessor<T>` for `LayoutStorage` field projections
        // passed to `|layout|::read` / `|layout|::write` / `|layout|::swap`.
        if let (Some(er), Some(ar)) = (
            self.typed.type_pool.row(expected),
            self.typed.type_pool.row(actual),
        ) && er.kind == TypeKind::Reference
            && ar.kind == TypeKind::Reference
            && (er.data_second == ar.data_second
                || (er.data_second == REFERENCE_ACCESS_SHARED
                    && ar.data_second == REFERENCE_ACCESS_MUTABLE))
            && let (Some(exp_inner), Some(act_inner)) =
                (TypeId::new(er.data_first), TypeId::new(ar.data_first))
            && let Some(exp_inner_row) = self.typed.type_pool.row(exp_inner)
            && exp_inner_row.kind == TypeKind::GenericInstance
            && exp_inner_row.data_third == 1
            && self.resolved.intrinsic(exp_inner_row.data_first)
                == Some(IntrinsicDeclaration::Accessor)
            && let Some(&arg_raw) = self
                .typed
                .type_pool
                .arguments_slice(exp_inner_row.data_second, 1)
                .first()
            && let Some(accessor_elem) = TypeId::new(arg_raw)
            && self
                .typed
                .type_pool
                .types_compatible(accessor_elem, act_inner)
        {
            return Some(expected);
        }

        // `LayoutStorage<T, L>` initialized directly from a value of its underlying carrier `T`
        // (e.g. `mutable record: LayoutStorage<Envelope<...>, EnvelopeLayout<...>> = Envelope { .. }`).
        if let Some(exp_row) = self.typed.type_pool.row(expected)
            && exp_row.kind == TypeKind::GenericInstance
            && exp_row.data_third >= 1
            && self.resolved.intrinsic(exp_row.data_first)
                == Some(IntrinsicDeclaration::LayoutStorage)
            && let Some(&carrier_raw) = self
                .typed
                .type_pool
                .arguments_slice(exp_row.data_second, exp_row.data_third)
                .first()
            && let Some(carrier_ty) = TypeId::new(carrier_raw)
            && self.overload_argument_compatible(carrier_ty, actual, 0)
        {
            let const_args_match = match (
                self.typed.type_pool.row(carrier_ty),
                self.typed.type_pool.row(actual),
            ) {
                (Some(cr), Some(ar))
                    if cr.kind == TypeKind::GenericInstance
                        && ar.kind == TypeKind::GenericInstance
                        && cr.data_first == ar.data_first
                        && cr.data_third == ar.data_third =>
                {
                    let owner_sym = cr.data_first;
                    let exp_args = self
                        .typed
                        .type_pool
                        .arguments_slice(cr.data_second, cr.data_third);
                    let act_args = self
                        .typed
                        .type_pool
                        .arguments_slice(ar.data_second, ar.data_third);
                    exp_args
                        .iter()
                        .zip(act_args)
                        .enumerate()
                        .all(|(idx, (&e_raw, &a_raw))| {
                            let is_const_param = self.generic_params.iter().any(|entry| {
                                entry.owner_symbol == owner_sym
                                    && entry.param_index == idx as u32
                                    && entry.is_const
                            });
                            if !is_const_param {
                                return true;
                            }
                            match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                                (Some(e), Some(a)) => self.const_arguments_compatible(e, a),
                                (None, _) | (_, None) => false,
                            }
                        })
                }
                _ => true,
            };
            if const_args_match {
                return Some(expected);
            }
        }

        // Machine signature compatibility when arity, parameters, and return types match
        // (including dependent const-indexed generic return types like `Indexed<limit>`).
        if let (Some(exp_row), Some(act_row)) = (
            self.typed.type_pool.row(expected),
            self.typed.type_pool.row(actual),
        ) && exp_row.kind == TypeKind::Machine
            && act_row.kind == TypeKind::Machine
            && exp_row.data_second == act_row.data_second
            && let (Some(exp_ret), Some(act_ret)) = (
                TypeId::new(exp_row.data_third),
                TypeId::new(act_row.data_third),
            )
            && self.overload_argument_compatible(exp_ret, act_ret, 0)
        {
            let exp_params = self
                .typed
                .type_pool
                .arguments_slice(exp_row.data_first, exp_row.data_second);
            let act_params = self
                .typed
                .type_pool
                .arguments_slice(act_row.data_first, act_row.data_second);
            let params_match = exp_params.iter().zip(act_params.iter()).all(|(&e, &a)| {
                matches!(
                    (TypeId::new(e), TypeId::new(a)),
                    (Some(et), Some(at)) if self.callable_access_matches(et, at) && self.overload_argument_compatible(et, at, 0)
                )
            });
            if params_match {
                return Some(expected);
            }
        }

        // Case-level / requires-level type equations (e.g. `requires Kind == u32 || Kind == u64`
        // or `data Owner<T> requires (self in Owner::Var) && T == Concrete`), also through matching references.
        let eq_direct = self.active_type_equations.iter().any(|&(gp, concrete)| {
            (gp == expected && self.overload_argument_compatible(concrete, actual, 0))
                || (gp == actual && self.overload_argument_compatible(expected, concrete, 0))
        });
        let eq_through_ref = if !eq_direct
            && let (Some(er), Some(ar)) = (
                self.typed.type_pool.row(expected),
                self.typed.type_pool.row(actual),
            )
            && er.kind == TypeKind::Reference
            && ar.kind == TypeKind::Reference
            && (er.data_second == ar.data_second
                || (er.data_second == REFERENCE_ACCESS_SHARED
                    && ar.data_second == REFERENCE_ACCESS_MUTABLE))
        {
            self.active_type_equations.iter().any(|&(gp, concrete)| {
                (gp == exp_peeled && self.overload_argument_compatible(concrete, act_peeled, 0))
                    || (gp == act_peeled
                        && self.overload_argument_compatible(exp_peeled, concrete, 0))
            })
        } else {
            false
        };
        if eq_direct || eq_through_ref {
            return Some(expected);
        }

        // Parameterized integer width `u<N>` / `i<N>` against a fixed-width integer of the same signedness.
        if let Some(signed) = self.is_generic_width_integer(expected)
            && let Some(act_row) = self.typed.type_pool.row(actual)
            && ((act_row.kind == TypeKind::Int && act_row.data_first == signed)
                || act_row.kind == TypeKind::UntypedInt)
        {
            return Some(expected);
        }
        if let Some(signed) = self.is_generic_width_integer(actual)
            && let Some(exp_row) = self.typed.type_pool.row(expected)
            && exp_row.kind == TypeKind::Int
            && exp_row.data_first == signed
        {
            return Some(expected);
        }

        if self.trait_application_satisfies(actual, expected) {
            if !self.receiving.machine.is_empty()
                && matches!(destination, Destination::Field { .. })
                && self.is_boundary_slot_expression(expression, actual, 0)
            {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    self.ast.expressions.source_span(expression),
                    Some(expected),
                    Some(actual),
                    "boundary slot view cannot be materialized in a runtime record; wrap it in an ordinary proxy conformance instead".into(),
                );
                return None;
            }
            return Some(expected);
        }

        if self.refuse_implicit_read(expression, actual, expected) {
            return None;
        }
        let is_different_provider_schema =
            self.typed.type_pool.row(expected).is_some_and(|row| {
                matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    && self.find_trait_schema(row.data_first).is_some()
            }) && self.typed.type_pool.row(actual).is_some_and(|row| {
                matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    && self.conformance_owners.contains(&row.data_first)
            });
        let message = if is_different_provider_schema {
            "provider belongs to a different schema than declared (TypeMismatch)".to_owned()
        } else {
            let mut msg = self.refusal_message(
                TypeRefusalKind::TypeMismatch,
                Some(expected),
                Some(actual),
                destination,
                Some(expression),
            );
            self.explain_generic_mismatch(destination, expected, actual, &mut msg);
            msg
        };
        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            self.ast.expressions.source_span(expression),
            Some(expected),
            Some(actual),
            message,
        );
        None
    }

    /// Select the type used to check an unannotated record literal's fields.
    /// A case takes its destination from the enclosing data declaration.
    fn record_destination(
        &mut self,
        literal: &syntax_trees::expression::TableStructLiteral,
        constructor: SymbolId,
        variant: Option<(u32, &str)>,
        expected: Option<TypeId>,
    ) -> TypeId {
        let owner = variant.map_or(constructor.raw(), |(owner, _)| owner);
        if let Some(expected) = expected {
            let candidate = self
                .unwrap_layout_storage_value_type(expected)
                .unwrap_or(expected);
            if let Some(row) = self.typed.type_pool.row(candidate)
                && row.data_first == owner
                && (row.kind == TypeKind::GenericInstance
                    || (variant.is_some() && row.kind == TypeKind::Data))
            {
                return candidate;
            }
        }
        let inferred = match variant {
            Some((_, case)) => self.infer_locator_literal(owner, case, literal),
            None => self.symbol_type(constructor),
        };
        inferred.unwrap_or_else(|| self.typed.type_pool.intern_data(owner))
    }

    /// Close the three const indices on the installed external binding types.
    /// An unused byte coordinate has zero width. The selected variant still
    /// undergoes ordinary field typing and the host checks the exact layout.
    pub(super) fn infer_locator_literal(
        &mut self,
        owner: u32,
        case: &str,
        literal: &syntax_trees::expression::TableStructLiteral,
    ) -> Option<TypeId> {
        if !self
            .data_sources
            .get(owner)
            .is_some_and(|source| self.resolved.external_binding_sources.contains(source))
        {
            return None;
        }
        let name = self.data_names.get(owner).copied()?;
        let mut widths = [0; 3];
        let locator = match (name, case) {
            ("ForeignBinding", "Syscall") => None,
            ("ForeignBinding", "DllImport") => {
                let [field] = self.ast.expressions.struct_fields(literal.fields) else {
                    return None;
                };
                let ExpressionNode::StructLiteral(import_handle) =
                    self.ast.expressions.expression(field.value)
                else {
                    return None;
                };
                Some(self.ast.expressions.struct_literal(*import_handle))
            }
            ("DllImport" | "ForeignExport", _) => Some(literal),
            _ => return None,
        };
        if let Some(locator) = locator {
            for field in self.ast.expressions.struct_fields(locator.fields) {
                let index = match (name, field.name.as_str(self.ast)) {
                    ("ForeignExport", "export" | "symbol" | "name") => 0,
                    ("ForeignExport", "version") => 1,
                    ("ForeignExport", "section") => 2,
                    (_, "ordinal") => continue,
                    ("ForeignExport", _) => return None,
                    (_, "library" | "object" | "install_name" | "module") => 0,
                    (_, "export" | "symbol" | "name") => 1,
                    (_, "version") => 2,
                    _ => return None,
                };
                widths[index] = match self.ast.expressions.expression(field.value) {
                    ExpressionNode::String(bytes) => bytes.len() as u64,
                    ExpressionNode::ArrayLiteral(elements) => elements.len() as u64,
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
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
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => return None,
                };
            }
        }
        let arguments = widths.map(|width| self.typed.type_pool.intern_const_u64(width).raw());
        Some(
            self.typed
                .type_pool
                .intern_generic_instance(owner, &arguments),
        )
    }

    // A case binding may be a projection of a saved match subject. Preserve
    // the selected declaration before distinct qualifiers share a pooled type.
    fn record_binding(
        &mut self,
        expression: ExpressionHandle,
        ty: TypeId,
        declared: TypeReferenceHandle,
    ) {
        let pool = &self.typed.type_pool;
        if declared.is_valid()
            && (pool.kind(pool.peel_references(ty)) == Some(TypeKind::GenericInstance)
                || self
                    .binding_domain(self.unwrap_transparent_alias_ref(declared))
                    .is_some())
            && let Some(slot) = self.dense_index.expression_slot(expression)
            && let Some(reference) = self.dense_index.type_reference_slot(declared)
        {
            self.typed.record_binding_reference(slot, reference);
        }
    }

    pub(super) fn type_expression(
        &mut self,
        handle: ExpressionHandle,
        expected_type: Option<TypeId>,
    ) -> Option<TypeId> {
        self.type_expression_in_context(handle, expected_type, Destination::Value)
    }

    pub(super) fn type_expression_in_context(
        &mut self,
        handle: ExpressionHandle,
        expected_type: Option<TypeId>,
        destination: Destination,
    ) -> Option<TypeId> {
        if !handle.is_valid() {
            return None;
        }
        let span = self.ast.expressions.source_span(handle);
        let inferred_type = match self.ast.expressions.expression(handle) {
            ExpressionNode::Integer(literal) => {
                if let Some(landing) = literal.landing() {
                    let landed_type =
                        type_id_from_landed_integer(&mut self.typed.type_pool, landing.landed_type);
                    let admitted = match literal.decimal_value_i128() {
                        Some(value) => landing.landed_type.admits_i128(value),
                        None => literal
                            .value_bignum()
                            .is_some_and(|value| landing.landed_type.admits(&value)),
                    };
                    if !admitted {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            Some(landed_type),
                            None,
                            format!(
                                "integer literal `{}` is outside `{}`",
                                literal.canonical_spelling(),
                                landing.landed_type.name()
                            ),
                        );
                        None
                    } else {
                        Some(landed_type)
                    }
                } else {
                    Some(TypeId::UNTYPED_INT)
                }
            }
            ExpressionNode::Float(spelling) => {
                if let Some(format) = spelling.literal(self.ast).and_then(|lit| lit.landing()) {
                    Some(type_id_from_float_format(format))
                } else {
                    Some(TypeId::UNTYPED_FLOAT)
                }
            }
            ExpressionNode::UndeterminedNaN(format) => Some(type_id_from_float_format(*format)),
            ExpressionNode::Boolean(_) => Some(self.truth_type(expected_type)),
            ExpressionNode::String(bytes) => {
                // Bind the literal itself before a surrounding domain cast
                // selects a declaration using this carrier.
                if let Some(expected) =
                    expected_type.filter(|&ty| self.byte_literal_destination(ty))
                {
                    if self.typed.type_pool.kind(expected) == Some(TypeKind::Array)
                        && let FixedArrayExtent::Literal(width) =
                            self.typed.type_pool.array_extent(expected)
                        && bytes.len() as u64 != width
                    {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            Some(expected),
                            Some(TypeId::STR),
                            format!(
                                "byte literal has {} bytes but the destination requires {width}",
                                bytes.len()
                            ),
                        );
                        None
                    } else {
                        Some(expected)
                    }
                } else {
                    Some(TypeId::STR)
                }
            }
            ExpressionNode::Name {
                members,
                application,
            } => {
                let resolved_symbol = self.resolved.expression_symbol(self.dense_index, handle);
                let idents = self.ast.expressions.identifier_path_members(*members);
                let name_text = idents.last().map_or("", |ident| ident.as_str(self.ast));
                if idents.len() == 1
                    && self
                        .state_opened_packages
                        .iter()
                        .any(|pkg| pkg.invalidated && pkg.dependent_locals.contains(&name_text))
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        None,
                        None,
                        "replacing the whole package invalidates a live dependent projection"
                            .to_owned(),
                    );
                }
                // Handle applied member paths such as `Header::<'bytes>::window` where
                // `members` is `["Header"]` and `application.member` carries `"window"`.
                if let Some(app) = application
                    && app.member.is_valid()
                    && let Some(static_member) = self.ast.expressions.static_member(app.member)
                    && let Some(symbol) = resolved_symbol
                {
                    let selected: Vec<_> = static_member.selected_members(self.ast).collect();
                    if let Some(&member_ident) = selected.last()
                        && let Some(signature) =
                            self.member_signature(symbol, member_ident.as_str(self.ast))
                    {
                        return Some(signature);
                    }
                    if !selected.is_empty()
                        && (self.data_names.contains_key(symbol.raw())
                            || self.find_alias(symbol.raw()).is_some())
                    {
                        let mut lowered_args = Vec::new();
                        for arg in &app.arguments {
                            if let Some(arg_ty) = self.lower_static_machine_argument(arg, span) {
                                lowered_args.push(arg_ty.raw());
                            }
                        }
                        if let Some(owner_name) = self.data_names.get(symbol.raw()).copied() {
                            let mut qualified = owner_name.to_owned();
                            for &part in &selected {
                                qualified.push_str("::");
                                qualified.push_str(part.as_str(self.ast));
                            }
                            let mut nested_sym = self
                                .lookup_data_symbol_by_name_in(&qualified, span.source_id)
                                .or_else(|| self.lookup_data_symbol_by_name(&qualified));
                            if nested_sym.is_none() && selected.len() >= 2 {
                                let mut parent_qualified = owner_name.to_owned();
                                for &part in &selected[..selected.len() - 1] {
                                    parent_qualified.push_str("::");
                                    parent_qualified.push_str(part.as_str(self.ast));
                                }
                                nested_sym = self
                                    .lookup_data_symbol_by_name_in(
                                        &parent_qualified,
                                        span.source_id,
                                    )
                                    .or_else(|| self.lookup_data_symbol_by_name(&parent_qualified));
                            }
                            if let Some(target_sym) = nested_sym {
                                if self.find_alias(target_sym).is_some() {
                                    return self.resolve_applied_alias_type(
                                        target_sym,
                                        &lowered_args,
                                        span,
                                    );
                                }
                                let ty = if lowered_args.is_empty() {
                                    self.typed.type_pool.intern_data(target_sym)
                                } else {
                                    self.typed
                                        .type_pool
                                        .intern_generic_instance(target_sym, &lowered_args)
                                };
                                return Some(ty);
                            }
                        }
                        if selected.len() == 1 && !lowered_args.is_empty() {
                            // Applied nullary sum case on a generic alias or sum (`Bits::<u32>::Clear`, `Flag::<u32>::Clear`).
                            if self.find_alias(symbol.raw()).is_some() {
                                return self.resolve_applied_alias_type(
                                    symbol.raw(),
                                    &lowered_args,
                                    span,
                                );
                            }
                            return Some(
                                self.typed
                                    .type_pool
                                    .intern_generic_instance(symbol.raw(), &lowered_args),
                            );
                        }
                    }
                }
                if let Some(binding) = self.lookup_local(resolved_symbol, name_text) {
                    let local_type = binding.type_id;
                    self.record_binding(handle, local_type, binding.type_reference);
                    Some(local_type)
                } else if let Some(symbol) = resolved_symbol {
                    if let Some(symbol_type) = self.symbol_type(symbol) {
                        Some(symbol_type)
                    } else if self.in_contract
                        && self.resolved.intrinsic(symbol.raw())
                            == Some(IntrinsicDeclaration::AddressBound)
                    {
                        // Like embed, the exclusive bound can exceed the executable carrier.
                        Some(TypeId::UNTYPED_INT)
                    } else if self.constant_depth > 0
                        && let Ok(index) = self
                            .inferred_constants
                            .binary_search_by_key(&symbol.raw(), |entry| entry.0.raw())
                    {
                        self.infer_constant(index)
                    } else if let Some(variant) = self.resolved_variant(handle) {
                        // Case values require a carrier. A bare name can be a value binder
                        // even when an unrelated sum declares a case with that spelling.
                        let variant = variant.owner_symbol;
                        let variant_owner_ty = expected_type
                            .filter(|&exp| {
                                self.typed.type_pool.row(exp).is_some_and(|row| {
                                    matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                                        && row.data_first == variant
                                })
                            })
                            .unwrap_or_else(|| self.typed.type_pool.intern_data(variant));
                        Some(variant_owner_ty)
                    } else if let Some((_, state_sig)) = self
                        .active_machine_states
                        .iter()
                        .rev()
                        .find(|(state_name, _)| *state_name == name_text)
                    {
                        Some(*state_sig)
                    } else if idents.len() >= 2
                        && let Some(signature) = self.member_signature(symbol, name_text)
                    {
                        Some(signature)
                    } else if let Some(active_param) = self
                        .active_generic_params
                        .iter()
                        .rev()
                        .find(|param| param.param_name == name_text)
                        .cloned()
                    {
                        if active_param.is_const {
                            Some(active_param.const_type.unwrap_or(TypeId::U64))
                        } else {
                            let canonical_sym = if let Some(existing) = self
                                .generic_params
                                .iter()
                                .find(|entry| {
                                    entry.owner_symbol == active_param.owner_symbol
                                        && entry.param_index == active_param.param_index
                                })
                                .and_then(|entry| entry.param_symbol)
                            {
                                existing.raw()
                            } else {
                                for entry in self.generic_params.iter_mut() {
                                    if entry.owner_symbol == active_param.owner_symbol
                                        && entry.param_index == active_param.param_index
                                        && entry.param_symbol.is_none()
                                    {
                                        entry.param_symbol = Some(symbol);
                                    }
                                }
                                symbol.raw()
                            };
                            Some(self.typed.type_pool.intern(
                                TypeKind::GenericParam,
                                canonical_sym,
                                active_param.param_index,
                                0,
                            ))
                        }
                    } else if matches!(
                        self.resolved.intrinsic(symbol.raw()),
                        Some(
                            IntrinsicDeclaration::Proposition
                                | IntrinsicDeclaration::Strict
                                | IntrinsicDeclaration::Identity
                                | IntrinsicDeclaration::TypeWitness
                        )
                    ) {
                        Some(TypeId::BOOL)
                    } else if matches!(
                        name_text,
                        "GlobalOrder" | "NoOrdering" | "ReceivePublish" | "Publish" | "Receive"
                    ) {
                        Some(TypeId::U32)
                    } else if is_target_namespace_entry_descriptor(
                        idents.first().map(|id| id.as_str(self.ast)),
                        idents.len(),
                    ) {
                        // Target-namespace entry-slot descriptor already validated by Stage 02
                        // (e.g. `linux_x86_64::ProgramEntry` in `Build::bind(...)`).
                        Some(self.typed.type_pool.intern_data(symbol.raw()))
                    } else if let Some(builtin_ty) =
                        builtin_type_from_name(&mut self.typed.type_pool, name_text)
                    {
                        Some(builtin_ty)
                    } else {
                        self.record_refusal(TypeRefusalKind::UnresolvedSymbol, span, None, None);
                        None
                    }
                } else if let Some((_, state_sig)) = self
                    .active_machine_states
                    .iter()
                    .rev()
                    .find(|(state_name, _)| *state_name == name_text)
                {
                    Some(*state_sig)
                } else if is_target_namespace_entry_descriptor(
                    idents.first().map(|id| id.as_str(self.ast)),
                    idents.len(),
                ) {
                    Some(TypeId::UNIT)
                } else if let Some(builtin_ty) =
                    builtin_type_from_name(&mut self.typed.type_pool, name_text)
                {
                    Some(builtin_ty)
                } else {
                    self.record_refusal(TypeRefusalKind::UnresolvedSymbol, span, None, None);
                    None
                }
            }
            ExpressionNode::Unary(unary) => {
                let operand_type = self.type_expression(unary.operand, None)?;
                match unary.operator {
                    UnaryOperator::LogicalNot => {
                        if self.is_boolean_carrier(operand_type) || operand_type == TypeId::NEVER {
                            Some(self.truth_type(expected_type))
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                Some(TypeId::BOOL),
                                Some(operand_type),
                            );
                            None
                        }
                    }
                    UnaryOperator::BitwiseNot => {
                        if self.typed.type_pool.is_integer(operand_type)
                            || self.is_generic_parameter_type(operand_type)
                            || self.is_generic_width_integer(operand_type).is_some()
                        {
                            Some(operand_type)
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            None
                        }
                    }
                    UnaryOperator::Dereference => {
                        let Some(row) = self.typed.type_pool.row(operand_type) else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            return None;
                        };
                        if row.kind == TypeKind::Reference {
                            TypeId::new(row.data_first)
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            None
                        }
                    }
                }
            }
            ExpressionNode::Binary(binary) => self.type_binary_expression(
                handle,
                binary.left,
                binary.operator,
                binary.right,
                span,
                expected_type,
            ),
            ExpressionNode::Borrow(borrow) => {
                let expected_referent = expected_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .filter(|row| row.kind == TypeKind::Reference)
                    .and_then(|row| TypeId::new(row.data_first))
                    .filter(|referent| {
                        // Do not push `Accessor<T>` down into the borrowed place so both
                        // `@place` (`@T`) and `@accessor` (`@Accessor<T>`) are validated at
                        // the borrow boundary against `@Accessor<T>`.
                        !self.typed.type_pool.row(*referent).is_some_and(|row| {
                            row.kind == TypeKind::GenericInstance
                                && row.data_third == 1
                                && self.resolved.intrinsic(row.data_first)
                                    == Some(IntrinsicDeclaration::Accessor)
                        })
                    });
                let referent_type = self.type_expression(borrow.target, expected_referent)?;
                let access_tag = match borrow.access {
                    ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                    ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                        REFERENCE_ACCESS_MUTABLE
                    }
                };
                // A shared loan of a mutable slice lends its payload when
                // the destination requires that same slice. A descriptor
                // destination still borrows the slot and keeps both layers.
                if access_tag == REFERENCE_ACCESS_SHARED
                    && let Some(payload) = expected_referent
                    && self.typed.type_pool.kind(payload) == Some(TypeKind::Slice)
                    && let Some(held) = self.typed.type_pool.row(referent_type)
                    && held.kind == TypeKind::Reference
                    && held.data_second == REFERENCE_ACCESS_MUTABLE
                    && TypeId::new(held.data_first) == Some(payload)
                {
                    Some(self.typed.type_pool.intern_reference(payload, access_tag))
                } else if let ExpressionNode::Indexed(indexed) =
                    self.ast.expressions.expression(borrow.target)
                    && matches!(
                        self.ast.expressions.expression(indexed.index),
                        ExpressionNode::Range(_)
                    )
                    && let Some(row) = self.typed.type_pool.row(referent_type)
                    && row.kind == TypeKind::Reference
                    && let Some(inner_slice) = TypeId::new(row.data_first)
                {
                    Some(
                        self.typed
                            .type_pool
                            .intern_reference(inner_slice, access_tag),
                    )
                } else {
                    Some(
                        self.typed
                            .type_pool
                            .intern_reference(referent_type, access_tag),
                    )
                }
            }
            ExpressionNode::Cast(cast_handle) => {
                let cast = self.ast.expressions.cast(*cast_handle);
                let is_domain_entry_cast =
                    matches!(cast.form, language_core::cast_form::CastForm::Entry(_));
                let operand_destination = match cast.form.entry() {
                    Some(entry)
                        if entry.kind == language_core::cast_form::CastEntryKind::Remove =>
                    {
                        self.resolved
                            .expression_symbol(self.dense_index, handle)
                            .map(Destination::RemovedDomain)
                            .unwrap_or(Destination::Value)
                    }
                    _ => Destination::Value,
                };
                let prev_in_cast_run = self.in_cast_run;
                if matches!(cast.form, language_core::cast_form::CastForm::Entry(entry) if !entry.first)
                {
                    self.in_cast_run = true;
                }
                let value_type = self.type_expression_in_context(
                    cast.value,
                    if is_domain_entry_cast {
                        expected_type
                    } else {
                        None
                    },
                    operand_destination,
                );
                self.in_cast_run = prev_in_cast_run;
                for &arg in self
                    .ast
                    .type_references
                    .type_reference_handles(cast.semantic_domain_arguments)
                {
                    let _ = self.lower_type_reference(arg, span);
                }
                if is_domain_entry_cast && let Some(carrier) = value_type {
                    self.select_imported_domain(
                        handle,
                        self.ast
                            .expressions
                            .identifier_path_members(cast.semantic_domain),
                        carrier,
                    );
                }
                if is_domain_entry_cast
                    && self
                        .resolved
                        .expression_symbol(self.dense_index, handle)
                        .is_none()
                {
                    let domain_idents = self
                        .ast
                        .expressions
                        .identifier_path_members(cast.semantic_domain);
                    if domain_idents.len() == 1 {
                        let dom_name = domain_idents[0].as_str(self.ast);
                        let has_carrier_domain = value_type
                            .is_some_and(|carrier| self.has_domain_on_carrier(dom_name, carrier));
                        if !has_carrier_domain {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidCast,
                                domain_idents[0].source_span(),
                                value_type,
                                None,
                                format!("undeclared domain `{dom_name}` in cast"),
                            );
                        }
                    }
                }
                let target_type = if is_domain_entry_cast {
                    value_type
                } else if cast.target_type.is_valid() {
                    let lowered = self.lower_type_reference(cast.target_type, span);
                    if let Some(recast_access) = cast.form.recast_access() {
                        let access_tag = match recast_access {
                            ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                            ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                                REFERENCE_ACCESS_MUTABLE
                            }
                        };
                        lowered.map(|ty| {
                            if self.typed.type_pool.kind(ty) == Some(TypeKind::Reference) {
                                ty
                            } else {
                                self.typed.type_pool.intern_reference(ty, access_tag)
                            }
                        })
                    } else {
                        lowered
                    }
                } else {
                    value_type
                };
                if target_type.is_none() {
                    self.record_refusal(TypeRefusalKind::InvalidCast, span, None, None);
                } else if is_domain_entry_cast && !self.in_cast_run {
                    self.check_cast_run(handle);
                } else if cast.form == language_core::cast_form::CastForm::Value
                    && cast.target_type.is_valid()
                    && let Some(domains) = self
                        .known_supplied_domains(cast.value)
                        .filter(|d| !d.is_empty())
                        .or_else(|| self.known_policy_domain(cast.value).map(|s| vec![s]))
                {
                    let names: Vec<&str> = domains
                        .iter()
                        .map(|&sym| self.domain_short_name(sym))
                        .collect();
                    let names_joined = names.join(", ");
                    let message = if value_type == target_type {
                        format!(
                            "this cast names a carrier on a domain-qualified value (`{names_joined}`); remove domains with `as -...` first"
                        )
                    } else {
                        format!(
                            "cannot cast domain-qualified value (`{names_joined}`) to a new carrier; remove domains first"
                        )
                    };
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidCast,
                        span,
                        target_type,
                        value_type,
                        message,
                    );
                }
                target_type
            }
            ExpressionNode::Indexed(indexed) => {
                let collection_type = self.type_expression(indexed.collection, None)?;
                let reference_access = self
                    .typed
                    .type_pool
                    .row(collection_type)
                    .filter(|row| row.kind == TypeKind::Reference)
                    .map_or(REFERENCE_ACCESS_SHARED, |row| row.data_second);
                let carrier = self.typed.type_pool.peel_references(collection_type);
                let element_type = match self.typed.type_pool.row(carrier) {
                    Some(row) if matches!(row.kind, TypeKind::Array | TypeKind::Slice) => {
                        TypeId::new(row.data_first)
                    }
                    Some(row) if row.kind == TypeKind::Str => Some(TypeId::U8),
                    _ => {
                        self.record_refusal(
                            TypeRefusalKind::NotIndexable,
                            span,
                            None,
                            Some(collection_type),
                        );
                        None
                    }
                };
                if matches!(
                    self.ast.expressions.expression(indexed.index),
                    ExpressionNode::Range(_)
                ) {
                    let _ = self.type_expression(indexed.index, None);
                    element_type.map(|elem| {
                        let slice_type = self.typed.type_pool.intern_slice(elem);
                        self.typed
                            .type_pool
                            .intern_reference(slice_type, reference_access)
                    })
                } else {
                    if let Some(index_type) = self.type_expression(indexed.index, Some(TypeId::U64))
                        && !self.typed.type_pool.is_integer(index_type)
                        && !self.is_generic_parameter_type(index_type)
                        && index_type != TypeId::NEVER
                    {
                        self.record_refusal(
                            TypeRefusalKind::TypeMismatch,
                            self.ast.expressions.source_span(indexed.index),
                            Some(TypeId::U64),
                            Some(index_type),
                        );
                    }
                    element_type
                }
            }
            ExpressionNode::Member(member_handle) => {
                let member = self.ast.expressions.member(*member_handle);
                let receiver_type = self.type_expression(member.receiver, None)?;
                let mut carrier = self.typed.type_pool.peel_references(receiver_type);
                // Unwrap transparent `LayoutStorage<T, Policy>` wrapper to its underlying carrier `T`.
                if let Some(row) = self.typed.type_pool.row(carrier)
                    && row.kind == TypeKind::GenericInstance
                    && row.data_third >= 1
                    && self.resolved.intrinsic(row.data_first)
                        == Some(IntrinsicDeclaration::LayoutStorage)
                    && let Some(&inner_raw) = self
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)
                        .first()
                    && let Some(inner_ty) = TypeId::new(inner_raw)
                {
                    carrier = self.typed.type_pool.peel_references(inner_ty);
                }
                let Some(carrier_row) = self.typed.type_pool.row(carrier) else {
                    self.record_refusal(
                        TypeRefusalKind::UnknownField,
                        span,
                        None,
                        Some(receiver_type),
                    );
                    return None;
                };
                if matches!(
                    carrier_row.kind,
                    TypeKind::Array | TypeKind::Slice | TypeKind::Str
                ) && member.case_variant.is_none()
                    && member.position.is_none()
                    && matches!(
                        member.member.as_str(self.ast),
                        "length" | "len" | "capacity"
                    )
                {
                    return Some(TypeId::U64);
                }
                let owner_symbol = match carrier_row.kind {
                    TypeKind::Data | TypeKind::GenericInstance => carrier_row.data_first,
                    TypeKind::Unit
                    | TypeKind::Bool
                    | TypeKind::Never
                    | TypeKind::Str
                    | TypeKind::Int
                    | TypeKind::Float
                    | TypeKind::UntypedInt
                    | TypeKind::UntypedFloat
                    | TypeKind::GenericParam
                    | TypeKind::Reference
                    | TypeKind::Slice
                    | TypeKind::Array
                    | TypeKind::Tuple
                    | TypeKind::Machine
                    | TypeKind::MathematicalSort
                    | TypeKind::MathematicalInteger
                    | TypeKind::PolicyInteger
                    | TypeKind::ConstInteger => {
                        self.record_refusal(
                            TypeRefusalKind::UnknownField,
                            span,
                            None,
                            Some(receiver_type),
                        );
                        return None;
                    }
                };
                let selected_variant = if let Some(variant) = &member.case_variant {
                    Some((owner_symbol, variant.as_str(self.ast)))
                } else if let ExpressionNode::SavedSubject(saved) =
                    self.ast.expressions.expression(member.receiver)
                    && saved.pattern_head.is_valid()
                {
                    self.pattern_variant(saved.pattern_head)
                } else {
                    None
                };
                let member_name = member.member.as_str(self.ast);
                let payload = |variant: &DataVariantEntry<'_>| {
                    variant
                        .fields
                        .iter()
                        .find(|field| match member.position {
                            Some(position) => field.field_index == position,
                            None => field.field_name == member_name,
                        })
                        .map(|field| (field.field_index, field.field_type, field.field_type_ref))
                };
                let field_lookup = if let Some((owner, name)) = selected_variant {
                    self.lookup_variant_by_owner_and_name(owner, name)
                        .filter(|_| owner == owner_symbol)
                        .and_then(payload)
                } else if let Some(origin) = &member.qualifier {
                    self.operation_field(owner_symbol, member_name, Some(origin.as_str(self.ast)))
                        .map(|signature| (0, signature, TypeReferenceHandle::invalid()))
                } else {
                    self.data_field(owner_symbol, member_name, member.position)
                        .map(|field| (field.field_index, field.field_type, field.field_type_ref))
                        .or_else(|| {
                            if member.position.is_some() {
                                return None;
                            }
                            let (_, variant) = self
                                .active_match_variants
                                .iter()
                                .rev()
                                .find(|(symbol, _)| *symbol == owner_symbol)?;
                            self.lookup_variant_by_owner_and_name(owner_symbol, variant)
                                .and_then(payload)
                        })
                        .or_else(|| {
                            self.data_variants
                                .iter()
                                .filter(|variant| variant.owner_symbol == owner_symbol)
                                .find_map(payload)
                        })
                        .or_else(|| {
                            if member.position.is_some() {
                                return None;
                            }
                            self.operation_field(owner_symbol, member_name, None)
                                .map(|signature| (0, signature, TypeReferenceHandle::invalid()))
                        })
                };
                let Some((field_index, raw_field_type, field_reference)) = field_lookup else {
                    if let Some(data_name) = self.data_names.get(owner_symbol).copied() {
                        let member_name = member.member.as_str(self.ast);
                        let is_quotient = self.ast.roots.items.iter().any(|&item| {
                            matches!(self.ast.items.item(item), Item::Data(data) if data.quotient.is_some())
                                && self.resolved.item_symbol(self.dense_index, item).map(SymbolId::raw)
                                    == Some(owner_symbol)
                        });
                        let message = if is_quotient {
                            format!(
                                "cannot access field `{member_name}` of opaque quotient `{data_name}`; project it through `Quotient::lift` or `Quotient::define`"
                            )
                        } else {
                            format!(
                                "data `{data_name}` has no field `{member_name}` (UnknownField)"
                            )
                        };
                        self.record_diagnostic(
                            TypeRefusalKind::UnknownField,
                            span,
                            None,
                            Some(receiver_type),
                            message,
                        );
                    } else {
                        self.record_refusal(
                            TypeRefusalKind::UnknownField,
                            span,
                            None,
                            Some(receiver_type),
                        );
                    }
                    return None;
                };
                let mut bindings = if carrier_row.kind == TypeKind::GenericInstance {
                    let arguments = self
                        .typed
                        .type_pool
                        .arguments_slice(carrier_row.data_second, carrier_row.data_third);
                    generic_bindings_for_owner(&self.generic_params, owner_symbol, arguments)
                } else {
                    Vec::new()
                };
                self.append_named_opening_bindings(member.receiver, owner_symbol, &mut bindings);
                let field_type = if bindings.is_empty() {
                    raw_field_type
                } else {
                    substitute_type(&mut self.typed.type_pool, raw_field_type, &bindings)
                };
                if let Some(expression_slot) = self.dense_index.expression_slot(handle) {
                    self.typed.record_member_field(expression_slot, field_index);
                }
                self.record_binding(handle, field_type, field_reference);
                if carrier_row.kind == TypeKind::GenericInstance {
                    self.typed.record_field_application(FieldApplicationEntry {
                        receiver_type: carrier,
                        field_symbol: field_index,
                        field_type,
                    });
                }
                Some(field_type)
            }
            ExpressionNode::Call(call) => {
                self.type_call_expression(handle, call, span, expected_type, destination)
            }
            ExpressionNode::StructLiteral(struct_literal_handle) => {
                let struct_literal = self.ast.expressions.struct_literal(*struct_literal_handle);
                let constructor = self.resolved.expression_symbol(self.dense_index, handle);
                let variant = self
                    .resolved_variant(handle)
                    .map(|entry| (entry.owner_symbol, entry.variant_name));
                let variant_name = variant.map(|(_, name)| name);
                let nominal_type = if struct_literal.application_type.is_valid() {
                    self.lower_type_reference(struct_literal.application_type, span)
                } else {
                    constructor.map(|symbol| {
                        self.record_destination(struct_literal, symbol, variant, expected_type)
                    })
                };

                let field_lookup_type =
                    nominal_type.map(|ty| self.unwrap_layout_storage_value_type(ty).unwrap_or(ty));
                let (owner_symbol, mut bindings) = field_lookup_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .map(|row| match row.kind {
                        TypeKind::Data => (Some(row.data_first), Vec::new()),
                        TypeKind::GenericInstance => {
                            let arguments = self
                                .typed
                                .type_pool
                                .arguments_slice(row.data_second, row.data_third);
                            let bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                row.data_first,
                                arguments,
                            );
                            (Some(row.data_first), bindings)
                        }
                        TypeKind::Unit
                        | TypeKind::Bool
                        | TypeKind::Never
                        | TypeKind::Str
                        | TypeKind::Int
                        | TypeKind::Float
                        | TypeKind::UntypedInt
                        | TypeKind::UntypedFloat
                        | TypeKind::GenericParam
                        | TypeKind::Reference
                        | TypeKind::Slice
                        | TypeKind::Array
                        | TypeKind::Tuple
                        | TypeKind::Machine
                        | TypeKind::MathematicalSort
                        | TypeKind::MathematicalInteger
                        | TypeKind::PolicyInteger
                        | TypeKind::ConstInteger => (None, Vec::new()),
                    })
                    .unwrap_or((None, Vec::new()));

                if let Some(owner) = owner_symbol {
                    self.validate_operation_record_literal(owner, struct_literal, span);
                }
                for field in self.ast.expressions.struct_fields(struct_literal.fields) {
                    let field_name = field.name.as_str(self.ast);
                    let named_field = owner_symbol
                        .and_then(|owner| self.data_field_by_name.get(owner, field_name))
                        .copied();
                    let raw_expected_field_type = owner_symbol.and_then(|owner| {
                        if let Some(origin) = &field.qualifier {
                            return self.operation_field(
                                owner,
                                field_name,
                                Some(origin.as_str(self.ast)),
                            );
                        }
                        if let Some(var_name) = variant_name
                            && let Some(variant) =
                                self.lookup_variant_by_owner_and_name(owner, var_name)
                        {
                            return variant
                                .fields
                                .iter()
                                .find(|pf| pf.field_name == field_name)
                                .map(|pf| pf.field_type);
                        }
                        named_field
                            .map(|field| self.data_fields[field.index].field_type)
                            .or_else(|| self.operation_field(owner, field_name, None))
                    });
                    let expected_field_type = raw_expected_field_type
                        .map(|ty| substitute_type(&mut self.typed.type_pool, ty, &bindings));
                    if let Some(owner) = owner_symbol
                        && expected_field_type.is_none()
                    {
                        if let Some(data_name) = self.data_names.get(owner).copied() {
                            self.record_diagnostic(
                                TypeRefusalKind::UnknownField,
                                field.name.source_span(),
                                nominal_type,
                                None,
                                format!(
                                    "data `{data_name}` has no field `{field_name}` (UnknownField)"
                                ),
                            );
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::UnknownField,
                                field.name.source_span(),
                                nominal_type,
                                None,
                            );
                        }
                    }
                    let field_is_mathematical_evidence =
                        named_field.is_some_and(|field| field.requires_evidence);
                    if field_is_mathematical_evidence {
                        let cited_symbol = self
                            .resolved
                            .expression_symbol(self.dense_index, field.value);
                        let is_checked_machine = matches!(
                            self.ast.expressions.expression(field.value),
                            ExpressionNode::Name { .. }
                        ) && cited_symbol.is_some_and(|sym| {
                            self.top_level_machine_by_symbol.contains_key(sym.raw())
                                || self.resolved.conformance_member_owner(sym).is_some()
                        });
                        if !is_checked_machine {
                            let _ = self.type_expression(field.value, None);
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                self.ast.expressions.source_span(field.value),
                                expected_field_type,
                                None,
                                "mathematical evidence field initializer must cite a checked machine"
                                    .to_owned(),
                            );
                            continue;
                        }
                    }
                    let field_type_ref = owner_symbol.and_then(|owner| {
                        if let Some(variant_name) = variant_name {
                            return self
                                .lookup_variant_by_owner_and_name(owner, variant_name)?
                                .fields
                                .iter()
                                .find(|payload| payload.field_name == field_name)
                                .map(|payload| payload.field_type_ref);
                        }
                        named_field.map(|field| field.first_reference)
                    });
                    let field_destination = Destination::Field {
                        owner: owner_symbol,
                        declared: raw_expected_field_type,
                    };
                    if let (Some(exp_ty), Some(fref)) = (expected_field_type, field_type_ref) {
                        self.check_binding_domains(exp_ty, fref, field.value, field_destination);
                        // A variant payload may acquire its reference qualification
                        // from the sum's type arguments at specialization.
                        if variant_name.is_none()
                            && self.typed.type_pool.kind(exp_ty) == Some(TypeKind::Reference)
                            && self.binding_domain(fref).is_none()
                            && let ExpressionNode::Cast(cast_handle) =
                                self.ast.expressions.expression(field.value)
                            && matches!(
                                self.ast.expressions.cast(*cast_handle).form,
                                language_core::cast_form::CastForm::Entry(entry)
                                    if entry.kind == language_core::cast_form::CastEntryKind::Add
                            )
                            && let Some(added_dom) = self
                                .resolved
                                .expression_symbol(self.dense_index, field.value)
                            && let Some(message) = self.binding_domain_message(
                                None,
                                Some(added_dom),
                                field_destination,
                            )
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::DomainConstraint,
                                self.ast.expressions.source_span(field.value),
                                Some(exp_ty),
                                Some(exp_ty),
                                message,
                            );
                        }
                    }
                    if let Some(exp_ty) = expected_field_type
                        && let Some(exp_row) = self.typed.type_pool.row(exp_ty)
                        && exp_row.kind == TypeKind::GenericParam
                        && owner_symbol.is_some_and(|owner| {
                            self.generic_params.iter().any(|gp| {
                                gp.owner_symbol == owner
                                    && gp.param_symbol.map(SymbolId::raw)
                                        == Some(exp_row.data_first)
                            })
                        })
                    {
                        if let Some(actual_ty) = self.type_expression(field.value, None) {
                            bindings.push((exp_row.data_first, actual_ty));
                        }
                    } else if let Some(exp_ty) = expected_field_type
                        && let Some(exp_row) = self.typed.type_pool.row(exp_ty)
                        && exp_row.kind == TypeKind::GenericInstance
                        && self.resolved.intrinsic(exp_row.data_first)
                            == Some(IntrinsicDeclaration::TypeWitness)
                    {
                        if let Some(actual_ty) = self.type_expression(field.value, None)
                            && let Some(owner) = owner_symbol
                            && let Some(witness_sym) = self.generic_params.iter().find_map(|gp| {
                                (gp.owner_symbol == owner && gp.param_name == field_name)
                                    .then_some(gp.param_symbol)
                                    .flatten()
                            })
                        {
                            bindings.push((witness_sym.raw(), actual_ty));
                        }
                    } else {
                        let _ = self.type_at_destination(
                            field.value,
                            expected_field_type,
                            Destination::Field {
                                owner: owner_symbol,
                                declared: raw_expected_field_type,
                            },
                        );
                    }
                }
                nominal_type
            }
            ExpressionNode::ArrayLiteral(elements) => {
                let element_handles = self.ast.expressions.expression_handles(*elements);
                let expected_element = expected_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .filter(|row| matches!(row.kind, TypeKind::Array | TypeKind::Slice))
                    .and_then(|row| TypeId::new(row.data_first));
                let mut unified_element = expected_element;
                for &element_handle in element_handles {
                    if let Some(element_type) = self.type_at_destination(
                        element_handle,
                        unified_element,
                        Destination::ArrayElement,
                    ) {
                        unified_element = match unified_element {
                            None => Some(element_type),
                            Some(current) => {
                                self.typed.type_pool.unify_types(current, element_type)
                            }
                        };
                    }
                }
                let final_element = unified_element.unwrap_or(TypeId::UNIT);
                self.typed.type_pool.intern_array(
                    final_element,
                    FixedArrayExtent::Literal(element_handles.len() as u64),
                )
            }
            ExpressionNode::Block(block) => {
                let saved_scope_depth = self.local_bindings.len();
                let stmts = self.ast.statements.block_statements(block.statements);
                for &statement_handle in stmts {
                    self.type_statement(statement_handle, expected_type.unwrap_or(TypeId::UNIT));
                }
                let result = if block.tail.is_valid() {
                    self.type_at_destination(block.tail, expected_type, destination)
                } else if stmts.last().is_some_and(|&last| {
                    matches!(
                        self.ast.statements.statement(last),
                        StatementNode::Transition(_) | StatementNode::Dispatch(_)
                    )
                }) {
                    Some(TypeId::NEVER)
                } else {
                    Some(TypeId::UNIT)
                };
                self.local_bindings.truncate(saved_scope_depth);
                result
            }
            ExpressionNode::Match(match_expression) => {
                let mut subject_types = Vec::new();
                for &capture_handle in self.ast.expressions.match_captures(*match_expression) {
                    let subject = self.ast.expressions.match_subject(capture_handle).subject;
                    subject_types.push(self.type_expression(subject, None).map(|ty| (subject, ty)));
                }
                let mut unified_result = expected_type;
                let mut first_arm_domains: Option<Vec<SymbolId>> = None;
                // A case equation may justify an arm locally without constraining
                // the next arm. Keep the first concrete witness for diagnostics only.
                let mut arm_witness = None;
                // Neither an uninhabited arm nor an anonymous number chooses a
                // carrier for its peers. Keep the first number as a fallback
                // when no arm supplies a concrete result.
                let mut deferred_arms = Vec::new();
                let mut anonymous_result = None;
                for arm in self.ast.expressions.match_arms(match_expression.arms) {
                    let saved_scope_depth = self.local_bindings.len();
                    let saved_equations = self.active_type_equations.len();
                    let saved_variants = self.active_match_variants.len();
                    for (slot_index, &pattern) in self
                        .ast
                        .expressions
                        .match_patterns(arm.patterns)
                        .iter()
                        .enumerate()
                    {
                        self.type_match_pattern(
                            pattern,
                            subject_types.get(slot_index).copied().flatten(),
                        );
                    }
                    if arm.guard.is_valid() {
                        self.check_bool_condition(arm.guard);
                    }
                    let destination = Destination::Arm(arm_witness);
                    self.last_builtin_truth_comparison = None;
                    if let Some(arm_type) =
                        self.type_at_destination(arm.value, unified_result, destination)
                    {
                        if matches!(
                            self.typed.type_pool.kind(arm_type),
                            Some(
                                TypeKind::Int
                                    | TypeKind::Bool
                                    | TypeKind::Float
                                    | TypeKind::UntypedInt
                                    | TypeKind::UntypedFloat
                            )
                        ) && let Some(arm_domains) = self.known_supplied_domains(arm.value)
                        {
                            if let Some(ref prev_domains) = first_arm_domains {
                                if prev_domains != &arm_domains {
                                    self.record_diagnostic(
                                        TypeRefusalKind::DomainConstraint,
                                        self.ast.expressions.source_span(arm.value),
                                        unified_result,
                                        Some(arm_type),
                                        "match arms must have the exact same domain set".to_owned(),
                                    );
                                }
                            } else {
                                first_arm_domains = Some(arm_domains);
                            }
                        }
                        if unified_result.is_none()
                            && matches!(arm_type, TypeId::UNTYPED_INT | TypeId::UNTYPED_FLOAT)
                        {
                            anonymous_result.get_or_insert(arm_type);
                            deferred_arms.push((arm.value, arm_type, false));
                        } else if unified_result.is_none() && self.is_never_type(arm_type) {
                            deferred_arms.push((arm.value, arm_type, false));
                        } else if unified_result.is_none()
                            && arm_type == TypeId::BOOL
                            && self.fresh_truth_arm(arm.value)
                        {
                            anonymous_result.get_or_insert(arm_type);
                            deferred_arms.push((arm.value, arm_type, true));
                        } else {
                            if let Some(common) = unified_result {
                                let witness = self.active_type_equations[saved_equations..]
                                    .iter()
                                    .find_map(|&(parameter, concrete)| {
                                        (parameter == common).then_some(concrete)
                                    });
                                if arm_witness.is_none() {
                                    arm_witness = witness;
                                }
                            }
                            unified_result = match unified_result {
                                None => Some(arm_type),
                                Some(current) => {
                                    self.typed.type_pool.unify_types(current, arm_type)
                                }
                            };
                        }
                    }
                    self.active_match_variants.truncate(saved_variants);
                    self.active_type_equations.truncate(saved_equations);
                    self.local_bindings.truncate(saved_scope_depth);
                }
                if let Some(result) = unified_result.or(anonymous_result) {
                    for (expression, actual, is_fresh_truth) in deferred_arms {
                        if is_fresh_truth
                            && actual == TypeId::BOOL
                            && result != actual
                            && self.is_boolean_carrier(result)
                        {
                            for value in Self::arm_result_path(self.ast, expression) {
                                let slot = self.dense_index.expression_slot(value)?;
                                self.typed
                                    .bind_expression_type(slot, result)
                                    .then_some(())?;
                            }
                        } else {
                            self.apply_at_destination(
                                expression,
                                result,
                                actual,
                                Destination::Arm(None),
                            );
                        }
                    }
                    Some(result)
                } else {
                    deferred_arms.first().map(|&(_, actual, _)| actual)
                }
            }
            ExpressionNode::Range(range) => {
                let start_type = self.type_expression_with_expected(range.start, expected_type);
                let end_type = self.type_expression_with_expected(
                    range.end,
                    expected_type
                        .or(start_type)
                        .filter(|&t| t != TypeId::UNTYPED_INT),
                );
                start_type
                    .filter(|&t| t != TypeId::UNTYPED_INT)
                    .or(end_type)
                    .or(expected_type)
                    .or(Some(TypeId::U64))
            }
            ExpressionNode::Membership(membership_handle) => {
                let membership = self.ast.expressions.membership(*membership_handle);
                let value_type = self.type_expression(membership.value, None);
                for &arg in self
                    .ast
                    .type_references
                    .type_reference_handles(membership.domain_arguments)
                {
                    let _ = self.lower_type_reference(arg, span);
                }
                let members = self
                    .ast
                    .expressions
                    .identifier_path_members(membership.domain);
                if let Some(actual) = value_type
                    && let Some(domain) = self
                        .select_imported_domain(handle, members, actual)
                        .or_else(|| self.resolve_membership_domain_symbol(members, Some(handle)))
                {
                    self.check_domain_carrier(
                        domain,
                        membership.domain_arguments,
                        actual,
                        self.ast.expressions.source_span(membership.value),
                        Some(membership.value),
                        match members {
                            [member] => Some(member),
                            _ => None,
                        },
                    );
                }
                Some(self.truth_type(expected_type))
            }
            ExpressionNode::ZeroValue(type_ref) | ExpressionNode::TypeExpression(type_ref) => {
                self.lower_type_reference(*type_ref, span)
            }
            ExpressionNode::SavedSubject(saved) => {
                let subject = self.ast.expressions.match_subject(saved.capture).subject;
                self.dense_index
                    .expression_slot(subject)
                    .and_then(|slot| self.typed.expression_type(slot))
            }
            ExpressionNode::Atomic(atomic) => {
                let _ = self.type_expression(atomic.value, None);
                self.type_expression(atomic.result, expected_type)
            }
            ExpressionNode::RequirementBinding(binding) => {
                if binding.machine.is_valid() {
                    let machine_ty = self.type_expression(binding.machine, None);
                    let machine_symbol = self
                        .resolved
                        .expression_symbol(self.dense_index, binding.machine);
                    let is_local = matches!(
                        self.ast.expressions.expression(binding.machine),
                        ExpressionNode::Name { members, .. }
                            if self
                                .ast
                                .expressions
                                .identifier_path_members(*members)
                                .len()
                                == 1
                                && self
                                    .lookup_local(
                                        machine_symbol,
                                        self.ast
                                            .expressions
                                            .identifier_path_members(*members)[0]
                                            .as_str(self.ast),
                                    )
                                    .is_some()
                    );
                    let is_plain_machine = !is_local
                        && machine_symbol.is_some_and(|sym| {
                            self.top_level_machine_by_symbol.contains_key(sym.raw())
                        });
                    if !is_plain_machine {
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            None,
                            None,
                            "only a plain machine can be bound to a trait requirement".to_owned(),
                        );
                    } else if let Some(sym) = machine_symbol
                        && self
                            .machine_satisfies
                            .iter()
                            .any(|(machine, _, _, _, _)| *machine == sym)
                    {
                        let machine_name = self
                            .registered_machine(sym)
                            .map(|machine| machine.declaration.name.as_str(self.ast))
                            .unwrap_or("machine");
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            None,
                            None,
                            format!(
                                "cannot bind declared conformer `{machine_name}`: it is already bound to its requirement and cannot be rebound"
                            ),
                        );
                    }
                    machine_ty
                } else {
                    let owner = self.resolved.expression_symbol(self.dense_index, handle)?;
                    let req_name = binding.requirement.as_str(self.ast).to_owned();
                    let mut raw_args = Vec::new();
                    for &arg_handle in self
                        .ast
                        .type_references
                        .type_reference_handles(binding.trait_arguments)
                    {
                        if let Some(ty) = self.lower_type_reference(arg_handle, span) {
                            raw_args.push(ty.raw());
                        }
                    }
                    self.lookup_trait_method_by_symbol(owner.raw(), &req_name)
                        .map(|method| (method.id.trait_symbol, method.signature_type))
                        .map(|(trait_sym, sig)| {
                            if raw_args.is_empty() {
                                sig
                            } else {
                                let bindings = generic_bindings_for_owner(
                                    &self.generic_params,
                                    trait_sym,
                                    &raw_args,
                                );
                                substitute_type(&mut self.typed.type_pool, sig, &bindings)
                            }
                        })
                }
            }
        };

        if let Some(type_id) = inferred_type {
            self.record_expression_type(handle, type_id);
        }
        inferred_type
    }

    pub(super) fn record_expression_type(&mut self, handle: ExpressionHandle, type_id: TypeId) {
        if let Some(slot) = self.dense_index.expression_slot(handle) {
            let _ = self.typed.bind_expression_type(slot, type_id);
        }
        self.typed.metrics.typed_expressions =
            self.typed.metrics.typed_expressions.saturating_add(1);
    }

    fn append_named_opening_bindings(
        &mut self,
        receiver: ExpressionHandle,
        owner_symbol: u32,
        bindings: &mut Vec<(u32, TypeId)>,
    ) {
        let ExpressionNode::Name {
            members,
            application: None,
        } = self.ast.expressions.expression(receiver)
        else {
            return;
        };
        let [identifier] = self.ast.expressions.identifier_path_members(*members) else {
            return;
        };
        let binding_name = identifier.as_str(self.ast);
        let Some(mut type_ref) = self
            .state_binding_type_refs
            .iter()
            .rev()
            .find(|(name, _)| *name == binding_name)
            .map(|(_, reference)| *reference)
        else {
            return;
        };
        loop {
            match self.ast.type_references.type_reference(type_ref) {
                TypeReferenceNode::Reference { referee, .. } => type_ref = *referee,
                TypeReferenceNode::Constrained { base_type, .. } => type_ref = *base_type,
                TypeReferenceNode::FixedArray { .. }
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
        let TypeReferenceNode::Generic { arguments, .. } =
            self.ast.type_references.type_reference(type_ref)
        else {
            return;
        };
        let argument_handles = self.ast.type_references.type_reference_handles(*arguments);
        for (argument_index, &argument_handle) in argument_handles.iter().enumerate() {
            if !matches!(
                self.ast.type_references.type_reference(argument_handle),
                TypeReferenceNode::SomeOpening(_)
            ) {
                continue;
            }
            let Some(opened_symbol) = self.resolved.type_symbol(self.dense_index, argument_handle)
            else {
                continue;
            };
            let Some(param_symbol) = self.generic_params.iter().find_map(|entry| {
                (entry.owner_symbol == owner_symbol
                    && entry.param_index == argument_index as u32
                    && entry.public_index.is_none())
                .then_some(entry.param_symbol)
                .flatten()
            }) else {
                continue;
            };
            let opened_type = self
                .symbol_type(opened_symbol)
                .unwrap_or_else(|| self.typed.type_pool.intern_data(opened_symbol.raw()));
            bindings.push((param_symbol.raw(), opened_type));
        }
    }

    fn validate_operation_record_literal(
        &mut self,
        owner_symbol: u32,
        struct_literal: &syntax_trees::expression::TableStructLiteral,
        span: SourceSpan,
    ) {
        let Some(Item::Trait(trait_def)) =
            SymbolId::new(owner_symbol).and_then(|symbol| self.root_declaration(symbol))
        else {
            return;
        };
        let base_trait = trait_def
            .refines
            .and_then(|ref_h| self.resolved.type_symbol(self.dense_index, ref_h))
            .and_then(|symbol| {
                let Item::Trait(base) = self.root_declaration(symbol)? else {
                    return None;
                };
                Some(base)
            });
        let effective_trait = base_trait.unwrap_or(trait_def);
        let wildcard_reach_closed = trait_def.refinement_clauses.iter().any(|clause| {
            clause.requirement.is_none()
                && !clause
                    .signature
                    .service_reach_keyword_source_spans
                    .is_empty()
        });
        let wildcard_allowed_reaches: Vec<SymbolId> = trait_def
            .refinement_clauses
            .iter()
            .filter(|clause| clause.requirement.is_none())
            .flat_map(|clause| {
                self.ast
                    .type_references
                    .type_reference_handles(clause.signature.service_reaches)
                    .iter()
                    .filter_map(|&r| self.resolved.type_symbol(self.dense_index, r))
            })
            .collect();

        for &sig_handle in self.ast.items.state_signatures(effective_trait.machines) {
            let sig = self.ast.items.state_signature(sig_handle);
            let method_name = sig.name.as_str(self.ast);
            if !sig.type_parameters.is_empty() {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    None,
                    None,
                    format!(
                        "runtime operation record cannot materialize open generic member `{method_name}`"
                    ),
                );
                return;
            }
            let matching_clause = trait_def.refinement_clauses.iter().find(|clause| {
                clause
                    .requirement
                    .as_ref()
                    .is_some_and(|req| req.as_str(self.ast) == method_name)
            });
            let reach_closed = !sig.service_reach_keyword_source_spans.is_empty()
                || wildcard_reach_closed
                || matching_clause.is_some_and(|clause| {
                    !clause
                        .signature
                        .service_reach_keyword_source_spans
                        .is_empty()
                });
            if !reach_closed {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    None,
                    None,
                    "runtime callable has an open service ceiling; write `reaches none` for empty reach or name the permitted services".to_owned(),
                );
                return;
            }
            let mut allowed_reaches: Vec<SymbolId> = self
                .ast
                .type_references
                .type_reference_handles(sig.service_reaches)
                .iter()
                .filter_map(|&r| self.resolved.type_symbol(self.dense_index, r))
                .collect();
            if wildcard_reach_closed {
                allowed_reaches = wildcard_allowed_reaches.clone();
            }
            if let Some(clause) = matching_clause
                && !clause
                    .signature
                    .service_reach_keyword_source_spans
                    .is_empty()
            {
                allowed_reaches = self
                    .ast
                    .type_references
                    .type_reference_handles(clause.signature.service_reaches)
                    .iter()
                    .filter_map(|&r| self.resolved.type_symbol(self.dense_index, r))
                    .collect();
            }
            for field in self.ast.expressions.struct_fields(struct_literal.fields) {
                if field.name.as_str(self.ast) != method_name {
                    continue;
                }
                let Some(val_sym) = self
                    .resolved
                    .expression_symbol(self.dense_index, field.value)
                else {
                    continue;
                };
                let selected_reaches = self.machine_service_reaches_for_symbol(val_sym);
                if selected_reaches
                    .iter()
                    .any(|service| !allowed_reaches.contains(service))
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        field.name.source_span(),
                        None,
                        None,
                        "selected machine exceeds the callable service ceiling".to_owned(),
                    );
                }
            }
        }
    }

    fn machine_service_reaches_for_symbol(&self, symbol: SymbolId) -> Vec<SymbolId> {
        for &item_handle in &self.ast.roots.items {
            match self.ast.items.item(item_handle) {
                Item::Machine(machine)
                    if self.resolved.item_symbol(self.dense_index, item_handle) == Some(symbol) =>
                {
                    return self
                        .ast
                        .type_references
                        .type_reference_handles(machine.service_reaches)
                        .iter()
                        .filter_map(|&r| self.resolved.type_symbol(self.dense_index, r))
                        .collect();
                }
                Item::Conformance(conf) => {
                    if let Some(owner) = self.resolved.item_symbol(self.dense_index, item_handle) {
                        for (ordinal, member) in self
                            .ast
                            .items
                            .conformance_members(conf.members)
                            .iter()
                            .enumerate()
                        {
                            if let syntax_trees::item::ConformanceMember::Machine(machine) = member
                                && self
                                    .resolved
                                    .conformance_member_symbol(owner.raw(), ordinal)
                                    == Some(symbol)
                            {
                                return self
                                    .ast
                                    .type_references
                                    .type_reference_handles(machine.service_reaches)
                                    .iter()
                                    .filter_map(|&r| self.resolved.type_symbol(self.dense_index, r))
                                    .collect();
                            }
                        }
                    }
                }
                Item::Capability(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_) => {}
            }
        }
        Vec::new()
    }
}
