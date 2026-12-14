use super::callback_bindings::identity;
use super::*;

impl<'t> Program<'t> {
    /// Read exact retained value bindings through the ordinary scalar owner.
    /// Declaration order determines the tuple; each binder must occur once.
    pub(in crate::read) fn bound_scalar_values(
        &self,
        id: MachineId,
        binders: &[(SymbolHandle, semantic_vocabulary::ScalarType)],
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) -> Checked<Vec<semantic_vocabulary::ScalarTerm>> {
        self.bound_scalar_values_in_scope(id, binders, application, false)
    }

    pub(super) fn bound_scalar_values_in_scope(
        &self,
        id: MachineId,
        binders: &[(SymbolHandle, semantic_vocabulary::ScalarType)],
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        rigid: bool,
    ) -> Checked<Vec<semantic_vocabulary::ScalarTerm>> {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        let foreign = |what| identity(id, what);
        let bindings = self
            .typed
            .expression_table
            .static_machine_application_bindings(application);
        if bindings.len() != binders.len() {
            return Err(foreign("value application has an incomplete binding tuple"));
        }
        let mut ordered = bindings.iter().collect::<Vec<_>>();
        ordered.sort_unstable_by_key(|binding| {
            (
                binding.parameter.arena_index(),
                binding.parameter.generation(),
            )
        });
        if ordered
            .windows(2)
            .any(|pair| pair[0].parameter == pair[1].parameter)
        {
            return Err(foreign("value application repeats a binder"));
        }
        let mut values = Vec::with_capacity(binders.len());
        for &(parameter, scalar_type) in binders {
            let Ok(position) = ordered.binary_search_by_key(
                &(parameter.arena_index(), parameter.generation()),
                |binding| {
                    (
                        binding.parameter.arena_index(),
                        binding.parameter.generation(),
                    )
                },
            ) else {
                return Err(foreign("value parameter has no unique retained binding"));
            };
            let binding = ordered[position];
            let StaticMachineBindingValue::Const(reference) = binding.value else {
                return Err(foreign("value parameter is not bound to a static value"));
            };
            values.push(self.bound_scalar_value(id, scalar_type, reference, rigid)?);
        }
        Ok(values)
    }

    /// One canonical scalar Const leaf, shared by scalar-only and mixed schema applications.
    /// The value is written as a type reference's operand, or as the static
    /// operand itself where a call keeps only that (a definition's binder);
    /// with `rigid`, one of the reading machine's own binders stands for its
    /// input.
    pub(in crate::read) fn bound_scalar_value<'a>(
        &self,
        id: MachineId,
        scalar_type: semantic_vocabulary::ScalarType,
        written: impl Into<StaticValue<'a>>,
        rigid: bool,
    ) -> Checked<semantic_vocabulary::ScalarTerm> {
        use crate::source_state::types::PrimitiveType;
        use semantic_vocabulary::{ScalarTerm, ScalarType};
        let foreign = |what| identity(id, what);
        let unserved = |what| refuse_at(id, Unserved::Call(what));
        let written_ref = match written.into() {
            StaticValue::Reference(reference) => {
                if !self
                    .typed
                    .type_reference_table
                    .contains_type_reference(reference)
                {
                    return Err(foreign("static value lost its retained type reference"));
                }
                let operand = self
                    .typed
                    .static_operand_from_type_reference(reference)
                    .map_err(foreign)?;
                let symbol = if operand.symbol.is_valid() {
                    operand.symbol
                } else {
                    match self.typed.type_reference_table.type_reference(reference) {
                        crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => {
                            *symbol
                        }
                        _ => SymbolHandle::invalid(),
                    }
                };
                (Some(reference), symbol, std::borrow::Cow::Owned(operand))
            }
            StaticValue::Operand(operand) => {
                (None, operand.symbol, std::borrow::Cow::Borrowed(operand))
            }
        };
        let (reference, symbol, operand) = written_ref;
        if rigid
            && symbol.is_valid()
            && let Some(input) = self.const_scope.iter().find(|input| {
                input.symbol == symbol && input.owner == id && input.scalar_type == scalar_type
            })
        {
            return Ok(ScalarTerm::value(input.value, scalar_type));
        }
        let primitive = match scalar_type {
            ScalarType::Integer(carrier) if !carrier.is_address() => {
                let fixed = carrier
                    .bits()
                    .and_then(|bits| {
                        numerics::integer_carrier::FixedInteger::new(
                            carrier.sign(),
                            u64::from(bits),
                        )
                    })
                    .ok_or_else(|| foreign("static value has an unresolved integer carrier"))?;
                PrimitiveType::Integer(fixed)
            }
            ScalarType::Boolean => PrimitiveType::Bool,
            _ => {
                return Err(unserved(
                    "value parameter has an unsupported scalar carrier",
                ));
            }
        };
        if rigid
            && let Some(reference) = reference
            && let crate::source_state::types::TypeReferenceNode::ConstExpression(root_expr) =
                *self.typed.type_reference_table.type_reference(reference)
            && !crate::source_state::domain::index_argument_is_closed(self.typed, reference)
        {
            use crate::source_state::expression::{BinaryOperator, UnaryOperator};
            enum OpenConstWork {
                Eval(
                    crate::source_state::expression::ExpressionHandle,
                    ScalarType,
                    usize,
                ),
                Unary(UnaryOperator, ScalarType),
                Binary {
                    operator: BinaryOperator,
                    operand_type: ScalarType,
                    count_type: Option<semantic_vocabulary::IntegerType>,
                },
            }
            let mut work = vec![OpenConstWork::Eval(root_expr, scalar_type, 0)];
            let mut terms: Vec<ScalarTerm> = Vec::new();
            let mut failed = false;
            while let Some(step) = work.pop() {
                match step {
                    OpenConstWork::Eval(expression, expected, depth) => {
                        if depth > 64
                            || !self.typed.expression_table.expression_is_valid(expression)
                        {
                            failed = true;
                            break;
                        }
                        match self.typed.expression_table.expression(expression) {
                            ExpressionNode::Boolean(value) if expected == ScalarType::Boolean => {
                                terms.push(ScalarTerm::Boolean(*value));
                            }
                            ExpressionNode::Integer(literal) => {
                                let source = SourceOrigin::of(
                                    self.typed.expression_table.source_span(expression),
                                );
                                let Ok((value, int_ty)) =
                                    self.literal(id, literal, Some(expected), source)
                                else {
                                    failed = true;
                                    break;
                                };
                                terms.push(ScalarTerm::Integer {
                                    scalar_type: int_ty,
                                    value,
                                });
                            }
                            ExpressionNode::Name(path) => {
                                let Some(name_sym) = path.resolved_symbol() else {
                                    failed = true;
                                    break;
                                };
                                if let Some(input) = self.const_scope.iter().find(|input| {
                                    input.owner == id
                                        && input.symbol == name_sym
                                        && input.scalar_type == expected
                                }) {
                                    terms.push(ScalarTerm::value(input.value, input.scalar_type));
                                    continue;
                                }
                                let expected_primitive = match expected {
                                    ScalarType::Integer(carrier) if !carrier.is_address() => {
                                        let Some(fixed) = carrier.bits().and_then(|bits| {
                                            numerics::integer_carrier::FixedInteger::new(
                                                carrier.sign(),
                                                u64::from(bits),
                                            )
                                        }) else {
                                            failed = true;
                                            break;
                                        };
                                        PrimitiveType::Integer(fixed)
                                    }
                                    ScalarType::Boolean => PrimitiveType::Bool,
                                    _ => {
                                        failed = true;
                                        break;
                                    }
                                };
                                let arg = crate::source_state::expression::StaticMachineArgument {
                                    symbol: name_sym,
                                    ..Default::default()
                                };
                                match self
                                    .typed
                                    .prepare_callable_scalar_argument(expected_primitive, &arg)
                                {
                                    Ok(ExpressionNode::Integer(literal)) => {
                                        let source = SourceOrigin::of(
                                            self.typed.expression_table.source_span(expression),
                                        );
                                        let Ok((value, int_ty)) =
                                            self.literal(id, &literal, Some(expected), source)
                                        else {
                                            failed = true;
                                            break;
                                        };
                                        terms.push(ScalarTerm::Integer {
                                            scalar_type: int_ty,
                                            value,
                                        });
                                    }
                                    Ok(ExpressionNode::Boolean(value))
                                        if expected == ScalarType::Boolean =>
                                    {
                                        terms.push(ScalarTerm::Boolean(value));
                                    }
                                    _ => {
                                        failed = true;
                                        break;
                                    }
                                }
                            }
                            ExpressionNode::Unary(unary) => match unary.operator {
                                UnaryOperator::LogicalNot if expected == ScalarType::Boolean => {
                                    work.push(OpenConstWork::Unary(unary.operator, expected));
                                    work.push(OpenConstWork::Eval(
                                        unary.operand,
                                        expected,
                                        depth + 1,
                                    ));
                                }
                                UnaryOperator::BitwiseNot
                                    if matches!(expected, ScalarType::Integer(_)) =>
                                {
                                    work.push(OpenConstWork::Unary(unary.operator, expected));
                                    work.push(OpenConstWork::Eval(
                                        unary.operand,
                                        expected,
                                        depth + 1,
                                    ));
                                }
                                _ => {
                                    failed = true;
                                    break;
                                }
                            },
                            ExpressionNode::Binary(binary)
                                if binary.policy
                                    == numerics::arithmetic::ArithmeticDomain::Exact =>
                            {
                                match binary.operator {
                                    BinaryOperator::Add
                                    | BinaryOperator::Subtract
                                    | BinaryOperator::Multiply
                                    | BinaryOperator::Divide
                                    | BinaryOperator::Modulo
                                    | BinaryOperator::BitwiseAnd
                                    | BinaryOperator::BitwiseOr
                                    | BinaryOperator::BitwiseXor
                                        if matches!(expected, ScalarType::Integer(_)) =>
                                    {
                                        work.push(OpenConstWork::Binary {
                                            operator: binary.operator,
                                            operand_type: expected,
                                            count_type: None,
                                        });
                                        work.push(OpenConstWork::Eval(
                                            binary.right,
                                            expected,
                                            depth + 1,
                                        ));
                                        work.push(OpenConstWork::Eval(
                                            binary.left,
                                            expected,
                                            depth + 1,
                                        ));
                                    }
                                    BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
                                        if matches!(expected, ScalarType::Integer(_)) =>
                                    {
                                        let count_scalar = self
                                            .infer_open_const_scalar_type(
                                                id,
                                                binary.right,
                                                depth + 1,
                                            )
                                            .unwrap_or(expected);
                                        let ScalarType::Integer(count_type) = count_scalar else {
                                            failed = true;
                                            break;
                                        };
                                        work.push(OpenConstWork::Binary {
                                            operator: binary.operator,
                                            operand_type: expected,
                                            count_type: Some(count_type),
                                        });
                                        work.push(OpenConstWork::Eval(
                                            binary.right,
                                            count_scalar,
                                            depth + 1,
                                        ));
                                        work.push(OpenConstWork::Eval(
                                            binary.left,
                                            expected,
                                            depth + 1,
                                        ));
                                    }
                                    BinaryOperator::Equal
                                    | BinaryOperator::NotEqual
                                    | BinaryOperator::Less
                                    | BinaryOperator::LessOrEqual
                                    | BinaryOperator::Greater
                                    | BinaryOperator::GreaterOrEqual
                                        if expected == ScalarType::Boolean =>
                                    {
                                        let Some(operand_type) = self
                                            .infer_open_const_scalar_type(
                                                id,
                                                binary.left,
                                                depth + 1,
                                            )
                                            .or_else(|| {
                                                self.infer_open_const_scalar_type(
                                                    id,
                                                    binary.right,
                                                    depth + 1,
                                                )
                                            })
                                        else {
                                            failed = true;
                                            break;
                                        };
                                        work.push(OpenConstWork::Binary {
                                            operator: binary.operator,
                                            operand_type,
                                            count_type: None,
                                        });
                                        work.push(OpenConstWork::Eval(
                                            binary.right,
                                            operand_type,
                                            depth + 1,
                                        ));
                                        work.push(OpenConstWork::Eval(
                                            binary.left,
                                            operand_type,
                                            depth + 1,
                                        ));
                                    }
                                    _ => {
                                        failed = true;
                                        break;
                                    }
                                }
                            }
                            _ => {
                                failed = true;
                                break;
                            }
                        }
                    }
                    OpenConstWork::Unary(operator, expected) => {
                        let Some(operand) = terms.pop() else {
                            failed = true;
                            break;
                        };
                        let operand = Box::new(operand);
                        match (operator, expected) {
                            (UnaryOperator::LogicalNot, ScalarType::Boolean) => {
                                terms.push(ScalarTerm::BooleanNot { operand });
                            }
                            (UnaryOperator::BitwiseNot, ScalarType::Integer(int_ty)) => {
                                terms.push(ScalarTerm::IntegerBitwiseNot {
                                    scalar_type: int_ty,
                                    operand,
                                });
                            }
                            _ => {
                                failed = true;
                                break;
                            }
                        }
                    }
                    OpenConstWork::Binary {
                        operator,
                        operand_type,
                        count_type,
                    } => {
                        let (Some(right), Some(left)) = (terms.pop(), terms.pop()) else {
                            failed = true;
                            break;
                        };
                        let left = Box::new(left);
                        let right = Box::new(right);
                        let built = match (operand_type, operator) {
                            (ScalarType::Integer(int_ty), BinaryOperator::Add) => {
                                ScalarTerm::ExactIntegerAdd {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::Subtract) => {
                                ScalarTerm::ExactIntegerSubtract {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::Multiply) => {
                                ScalarTerm::ExactIntegerMultiply {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::Divide) => {
                                ScalarTerm::ExactIntegerDivide {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::Modulo) => {
                                ScalarTerm::ExactIntegerRemainder {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::BitwiseAnd) => {
                                ScalarTerm::IntegerBitwiseAnd {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::BitwiseOr) => {
                                ScalarTerm::IntegerBitwiseOr {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::BitwiseXor) => {
                                ScalarTerm::IntegerBitwiseXor {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(value_type), BinaryOperator::ShiftLeft) => {
                                let Some(count_type) = count_type else {
                                    failed = true;
                                    break;
                                };
                                ScalarTerm::ExactIntegerShiftLeft {
                                    value_type,
                                    count_type,
                                    value: left,
                                    count: right,
                                }
                            }
                            (ScalarType::Integer(value_type), BinaryOperator::ShiftRight) => {
                                let Some(count_type) = count_type else {
                                    failed = true;
                                    break;
                                };
                                ScalarTerm::ExactIntegerShiftRight {
                                    value_type,
                                    count_type,
                                    value: left,
                                    count: right,
                                }
                            }
                            (ScalarType::Boolean, BinaryOperator::Equal) => {
                                ScalarTerm::BooleanEqual { left, right }
                            }
                            (ScalarType::Boolean, BinaryOperator::NotEqual) => {
                                ScalarTerm::BooleanNot {
                                    operand: Box::new(ScalarTerm::BooleanEqual { left, right }),
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::Equal) => {
                                ScalarTerm::IntegerEqual {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::NotEqual) => {
                                ScalarTerm::BooleanNot {
                                    operand: Box::new(ScalarTerm::IntegerEqual {
                                        scalar_type: int_ty,
                                        left,
                                        right,
                                    }),
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::Less) => {
                                ScalarTerm::IntegerLessThan {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::LessOrEqual) => {
                                ScalarTerm::IntegerLessOrEqual {
                                    scalar_type: int_ty,
                                    left,
                                    right,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::Greater) => {
                                ScalarTerm::IntegerLessThan {
                                    scalar_type: int_ty,
                                    left: right,
                                    right: left,
                                }
                            }
                            (ScalarType::Integer(int_ty), BinaryOperator::GreaterOrEqual) => {
                                ScalarTerm::IntegerLessOrEqual {
                                    scalar_type: int_ty,
                                    left: right,
                                    right: left,
                                }
                            }
                            _ => {
                                failed = true;
                                break;
                            }
                        };
                        terms.push(built);
                    }
                }
            }
            if !failed
                && terms.len() == 1
                && let Some(term) = terms.pop()
                && term.scalar_type() == scalar_type
            {
                return Ok(term);
            }
        }
        let value = self
            .typed
            .prepare_callable_scalar_argument(primitive, &operand)
            .map_err(unserved)?;
        Ok(match value {
            ExpressionNode::Integer(literal) => {
                let source = reference
                    .and_then(|reference| {
                        match *self.typed.type_reference_table.type_reference(reference) {
                            crate::source_state::types::TypeReferenceNode::ConstExpression(
                                expr,
                            ) => Some(SourceOrigin::of(
                                self.typed.expression_table.source_span(expr),
                            )),
                            _ => None,
                        }
                    })
                    .unwrap_or(SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent));
                let (value, scalar_type) = self.literal(id, &literal, Some(scalar_type), source)?;
                ScalarTerm::Integer { scalar_type, value }
            }
            ExpressionNode::Boolean(value) => ScalarTerm::Boolean(value),
            _ => return Err(foreign("static value did not retain its scalar meaning")),
        })
    }

    fn infer_open_const_scalar_type(
        &self,
        id: MachineId,
        expression: crate::source_state::expression::ExpressionHandle,
        depth: usize,
    ) -> Option<semantic_vocabulary::ScalarType> {
        use crate::source_state::expression::{BinaryOperator, UnaryOperator};
        use semantic_vocabulary::ScalarType;

        if depth > 64 || !self.typed.expression_table.expression_is_valid(expression) {
            return None;
        }
        match self.typed.expression_table.expression(expression) {
            ExpressionNode::Boolean(_) => Some(ScalarType::Boolean),
            ExpressionNode::Integer(literal) => {
                literal.landing()?;
                let source = SourceOrigin::of(self.typed.expression_table.source_span(expression));
                self.literal(id, literal, None, source)
                    .ok()
                    .map(|(_, int_ty)| ScalarType::Integer(int_ty))
            }
            ExpressionNode::Name(path) => {
                let name_sym = path.resolved_symbol()?;
                self.const_scope
                    .iter()
                    .find(|input| input.owner == id && input.symbol == name_sym)
                    .map(|input| input.scalar_type)
            }
            ExpressionNode::Unary(unary) => match unary.operator {
                UnaryOperator::LogicalNot => Some(ScalarType::Boolean),
                UnaryOperator::BitwiseNot => {
                    self.infer_open_const_scalar_type(id, unary.operand, depth + 1)
                }
                UnaryOperator::Dereference => None,
            },
            ExpressionNode::Binary(binary) => match binary.operator {
                BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual => Some(ScalarType::Boolean),
                BinaryOperator::Add
                | BinaryOperator::Subtract
                | BinaryOperator::Multiply
                | BinaryOperator::Divide
                | BinaryOperator::Modulo
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor => self
                    .infer_open_const_scalar_type(id, binary.left, depth + 1)
                    .or_else(|| self.infer_open_const_scalar_type(id, binary.right, depth + 1)),
                BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight => {
                    self.infer_open_const_scalar_type(id, binary.left, depth + 1)
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// The canonical values a call binds the requirement's parameters to.
    /// The retained declaration supplies its exact binder association;
    /// the authored list remains checked against that same application.
    /// With no value parameter the call may carry no static argument.
    pub(super) fn static_value_arguments(
        &self,
        id: MachineId,
        binders: &[(SymbolHandle, semantic_vocabulary::ScalarType)],
        declaration: SymbolHandle,
        application_handle: crate::source_state::static_applications::StaticMachineApplicationHandle,
        authored_arguments: &[crate::source_state::expression::StaticMachineArgument],
        rigid: bool,
    ) -> Checked<Vec<semantic_vocabulary::ScalarTerm>> {
        let foreign = |what| Err(identity(id, what));
        let table = &self.typed.expression_table;
        if application_handle.is_valid()
            && !table.static_machine_application_is_valid(application_handle)
        {
            return foreign("requirement call with a stale method application");
        }
        let (application, arguments, bindings) = if application_handle.is_valid() {
            (
                Some(table.static_machine_application(application_handle)),
                table.static_machine_application_arguments(application_handle),
                table.static_machine_application_bindings(application_handle),
            )
        } else {
            (None, &[][..], &[][..])
        };
        if let Some(application) = application
            && (!application.selected_machine_arguments.is_empty()
                || !application.input_selections.is_empty()
                || !application.lifetime_bindings.is_empty()
                || application.conformance_selection.is_some()
                || application.callable_contract_source.is_valid())
        {
            return Err(refuse_at(
                id,
                Unserved::Call("requirement call with a static application feature"),
            ));
        }
        // The call's own list, when it keeps one, is the application's.
        if !authored_arguments.is_empty() && authored_arguments != arguments {
            return foreign("requirement call whose static arguments differ from its application");
        }
        if binders.is_empty()
            && self
                .typed
                .closed_requirement_application(declaration)
                .is_some()
        {
            self.typed
                .require_closed_requirement_call_application(declaration, application_handle)
                .map_err(|reason| identity(id, reason))?;
            return Ok(Vec::new());
        }
        if arguments.len() != binders.len() || bindings.len() != binders.len() {
            return foreign("requirement call with static arguments");
        }
        if binders.is_empty() {
            return Ok(Vec::new());
        }
        if application.is_none_or(|application| application.binding_declaration != declaration) {
            return foreign("requirement call binds another declaration");
        }
        let parameters = if let Some(machine) = self.typed.machine_by_symbol(declaration) {
            self.typed.machine_callable_parameters(machine)
        } else if let Some((_, requirement)) = self.typed.trait_machine_signature(declaration) {
            self.typed
                .state_signature_type_parameters(requirement)
                .to_vec()
        } else {
            return foreign("requirement call lost its binding declaration");
        };
        let binders = self.value_binder_correspondence(id, binders, (&parameters).into())?;
        self.bound_scalar_values_in_scope(id, &binders, application_handle, rigid)
    }

    /// Generic calls retain one complete application. Each binder contributes
    /// its own type or value input without choosing a separate tuple-shaped path.
    /// A generic body calls a boundary requirement through its applied
    /// owner and with the method's own type arguments, as in
    /// `Identity::<Outer>::paired::<Inner>(value)`. The owner application
    /// selects the applied header (`Identity<Outer>`); the method arguments
    /// then bind that header's own type binders. Both stay rigid in the
    /// generic body; closed applications dispatch through their selected
    /// boundary instead.
    fn applied_owner_method_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        expression: &crate::source_state::expression::TableCallExpression,
        call: &StaticInvocation<'_>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use crate::source_state::data::TypeParameterKind;
        if !expression.requirement_application.is_valid()
            || call.authored_arguments.is_empty()
            || self
                .typed
                .closed_requirement_application(call.target)
                .is_some()
        {
            return Ok(None);
        }
        let Some((owner, method)) = self.typed.trait_machine_signature(call.target) else {
            return Ok(None);
        };
        if !owner.is_boundary || method.type_parameters.is_empty() {
            return Ok(None);
        }
        if expression.runtime_call.is_some()
            || expression.build_selection.is_valid()
            || expression.quotient_operation.is_some()
            || expression.private_layout_operation.is_some()
            || expression.installed_interrupt_operation.is_some()
            || expression.layout_query.is_some()
            || expression.native_code_layout.is_some()
            || expression.static_requirement_dispatch.is_some()
            || expression.exact_coercion_target.is_valid()
            || expression.static_machine_parameter.is_valid()
        {
            return Err(identity(
                id,
                "applied requirement call carries conflicting call metadata",
            ));
        }
        if !expression.evidence_arguments.is_empty()
            || !method.lifetime_parameters.is_empty()
            || self
                .typed
                .state_signature_type_parameters(method)
                .iter()
                .any(|parameter| parameter.kind != TypeParameterKind::Type)
        {
            return Err(refuse_at(
                id,
                Unserved::Call(
                    "applied requirement call with its own non-type static arguments or evidence",
                ),
            ));
        }
        if !self
            .typed
            .expression_table
            .static_machine_application_is_valid(expression.authored_machine_application)
        {
            return Err(identity(
                id,
                "requirement call has no live supplying application",
            ));
        }
        let lexical_owner = self
            .typed
            .expression_table
            .static_machine_application(expression.authored_machine_application)
            .lexical_owner;
        let scope = self
            .typed
            .applied_requirement_scope(lexical_owner, expression.requirement_application)
            .ok_or_else(|| identity(id, "requirement call lost its declaring application"))?;
        self.direct_selection(id, call.target, call.selection, call.binding)?;
        self.visible_to(id, call.target)?;
        // Typing keeps the method's own arguments as authored type
        // references in the caller's scope; it prepares no binding row for a
        // requirement whose owner is still open, so read them directly in
        // declared binder order.
        let parameters = self.typed.state_signature_type_parameters(method);
        if parameters.len() != call.authored_arguments.len() {
            return Err(crate::reject(
                id,
                source,
                "applied requirement call needs one type argument per method binder",
            ));
        }
        let mut types = Vec::with_capacity(parameters.len());
        let mut type_sources = Vec::with_capacity(parameters.len());
        for (parameter, argument) in parameters.iter().zip(call.authored_arguments) {
            if !argument.type_reference.is_valid()
                || argument.application.is_some()
                || argument.const_literal.is_some()
                || argument.evidence_projection.is_some()
            {
                return Err(crate::reject(
                    id,
                    source,
                    "applied requirement method argument must be one plain type",
                ));
            }
            types.push(self.value_type(id, argument.type_reference)?);
            type_sources.push((parameter.symbol, argument.type_reference));
        }
        let header =
            self.applied_service_requirement_at(id, call.target, &scope, types, type_sources)?;
        self.call_requirement_header(id, slots, header, call.arguments, source, None)
            .map(Some)
    }

    pub(super) fn generic_application_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &StaticInvocation<'_>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use crate::source_state::data::TypeParameterKind;

        let boundary = self
            .typed
            .trait_machine_signature(call.target)
            .filter(|(owner, method)| owner.is_boundary && !method.type_parameters.is_empty());
        let (target, has_runtime_receiver, has_conformance_bounds) =
            if let Some((owner, method)) = boundary {
                // An applied owner needs its complete service identity, in addition
                // to the method's own static arguments.
                if !owner.type_parameters.is_empty()
                    || !owner.lifetime_parameters.is_empty()
                    || self
                        .typed
                        .state_signature_type_parameters(method)
                        .iter()
                        .any(|parameter| {
                            !matches!(
                                parameter.kind,
                                TypeParameterKind::Type
                                    | TypeParameterKind::Const { .. }
                                    | TypeParameterKind::Value { .. }
                                    | TypeParameterKind::Machine { .. }
                            )
                        })
                {
                    return Ok(None);
                }
                (
                    method.symbol,
                    call.runtime_receiver && call.receiver != Some(owner.symbol),
                    false,
                )
            } else {
                let Some(target) = self.entered_machine(call.target) else {
                    return Ok(None);
                };
                let Some(machine) = self.typed.machine_by_symbol(target) else {
                    return Ok(None);
                };
                let parameters = self.typed.machine_type_parameters(machine);
                if parameters.is_empty()
                    || parameters.iter().any(|parameter| {
                        !matches!(
                            parameter.kind,
                            TypeParameterKind::Type
                                | TypeParameterKind::Const { .. }
                                | TypeParameterKind::Value { .. }
                                | TypeParameterKind::Machine { .. }
                                | TypeParameterKind::Proof { .. }
                        )
                    })
                {
                    return Ok(None);
                }
                (
                    target,
                    call.runtime_receiver
                        && !call.receiver.is_some_and(|qualifier| {
                            self.names_boundary_carrier(target, qualifier)
                        }),
                    !machine.conformance_bounds.is_empty(),
                )
            };
        if call.conflicting_metadata {
            return Err(identity(
                id,
                "generic application carries conflicting call metadata",
            ));
        }
        if has_runtime_receiver {
            return Err(crate::reject(
                id,
                source,
                "receiver expressions are not supported; pass values as explicit arguments",
            ));
        }
        if call.has_evidence_arguments || has_conformance_bounds {
            return Err(refuse_at(
                id,
                Unserved::Call("generic application with evidence or conformance bounds"),
            ));
        }
        self.direct_selection(id, call.target, call.selection, call.binding)?;
        let caller = self.machine_symbol(id)?;
        if target == caller
            && self.mathematical
            && self
                .typed
                .machine_by_symbol(target)
                .is_some_and(|machine| self.named_law_clause(machine).is_some())
        {
            // A recursive citation at the same universe and carrier tuple
            // uses the open theorem. These binders have no scalar operands.
            let prepared = self.application_bindings(
                id,
                caller,
                target,
                call.application,
                call.authored_arguments,
            )?;
            let typed = self.typed;
            let exact = |reference| {
                typed
                    .static_operand_from_type_reference(reference)
                    .ok()
                    .filter(|value| value.is_bare_declaration())
                    .map(|value| value.symbol)
            };
            use crate::source_state::static_applications::StaticMachineBindingValue as Binding;
            if !prepared.parameters.iter().all(|parameter| {
                prepared
                    .bindings
                    .get(&parameter.symbol)
                    .is_some_and(|binding| match binding.value {
                        Binding::Type(reference) | Binding::Const(reference) => {
                            exact(reference) == Some(parameter.symbol)
                        }
                        Binding::RuntimeValue { subject, .. } => subject == parameter.symbol,
                        _ => false,
                    })
            }) {
                return Err(refuse_at(
                    id,
                    Unserved::Call(
                        "recursive theorem citation changes its universe or carrier arguments",
                    ),
                ));
            }
            return self
                .call_of(id, slots, (id.into(), None), call.arguments, source, None)
                .map(Some);
        }
        let arguments = self.application_arguments(
            id,
            caller,
            target,
            call.application,
            call.authored_arguments,
        )?;
        let callee = if let Some((owner, requirement)) = boundary {
            self.require_ordinary_boundary_call(id, requirement.symbol)?;
            self.visible_to(id, target)?;
            self.declared_service(id, owner)?;
            self.require_closed_callable(id, requirement, "boundary requirement")?;
            if crate::source_state::boundary_completions::boundary_requirement_completion(
                self.typed, target,
            ) != semantic_vocabulary::BoundaryCompletion::NormalReturn
            {
                return Err(refuse_at(
                    id,
                    Unserved::Call("generic boundary call with a terminal completion"),
                ));
            }
            // Only the generic source check calls this rigid header. Closed
            // applications still dispatch through their selected boundary.
            // Scalar const binders remain rigid in the requirement's own
            // `const_scope`; only non-scalar (structural/enum) const binders
            // substitute through `source_scope`.
            let mut sources = arguments.type_sources;
            let header_parameters = self.typed.state_signature_type_parameters(requirement);
            sources.extend(
                arguments
                    .const_sources
                    .iter()
                    .copied()
                    .filter(|(binder, _)| {
                        !header_parameters.iter().any(|parameter| {
                    parameter.symbol == *binder
                        && matches!(
                            parameter.kind,
                            TypeParameterKind::Const { type_reference }
                                | TypeParameterKind::Value { type_reference }
                                if self.typed.primitive_type_reference(type_reference).is_some()
                        )
                })
                    }),
            );
            sources.extend(
                arguments
                    .callables
                    .iter()
                    .filter(|(_, argument)| argument.type_reference.is_valid())
                    .map(|(binder, argument)| (*binder, argument.type_reference)),
            );
            self.applied_requirement(id, requirement, arguments.types, sources)?
        } else if self.typed.sealed_callable(target).is_some_and(|intrinsic| {
            intrinsic.specializes_bodyless_header()
                || (matches!(
                    intrinsic,
                    language_core::sealed_intrinsics::SealedIntrinsic::PlacementLifecycle {
                        content: language_core::sealed_intrinsics::PlacementContent::Resident
                            | language_core::sealed_intrinsics::PlacementContent::Run,
                        ..
                    }
                ) && self.typed.access_borrow_factory(target).is_none())
        }) || matches!(
            self.typed.core_vocabulary(target),
            Some(
                language_core::core_vocabulary::CoreVocabulary::TaskRegister(_)
                    | language_core::core_vocabulary::CoreVocabulary::SegmentSelector(_)
            )
        ) {
            self.visible_to(id, target)?;
            // The generic caller proves the primitive's declared contract at
            // its own type arguments. The closed call names the checked boundary.
            let (_, header) = self
                .typed
                .bodyless_machine_signature(target)
                .map_err(|reason| identity(id, reason))?
                .ok_or_else(|| identity(id, "compiler operation lost its declared header"))?;
            let mut sources = arguments.type_sources;
            let header_parameters = self.typed.state_signature_type_parameters(&header);
            sources.extend(
                arguments
                    .const_sources
                    .iter()
                    .copied()
                    .filter(|(binder, _)| {
                        !header_parameters.iter().any(|parameter| {
                    parameter.symbol == *binder
                        && matches!(
                            parameter.kind,
                            TypeParameterKind::Const { type_reference }
                                | TypeParameterKind::Value { type_reference }
                                if self.typed.primitive_type_reference(type_reference).is_some()
                        )
                })
                    }),
            );
            sources.extend(
                arguments
                    .callables
                    .iter()
                    .filter(|(_, argument)| argument.type_reference.is_valid())
                    .map(|(binder, argument)| (*binder, argument.type_reference)),
            );
            self.applied_requirement(id, &header, arguments.types, sources)?
        } else if self.typed.machine_by_symbol(target).is_some_and(|m| {
            self.typed
                .symbols
                .sealed_declaration(target, m.name.as_str())
                == Some(
                    language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                        language_core::sealed_intrinsics::CompilerPrimitive::AtomicFence,
                    ),
                )
        }) {
            return Ok(None);
        } else if matches!(
            self.typed
                .compiler_primitive_schema(target)
                .map_err(|_| identity(
                    id,
                    "packed operation has no complete authenticated schema"
                ))?,
            Some((
                language_core::sealed_intrinsics::CompilerPrimitive::PackedInteger(_),
                _
            ))
        ) {
            if !arguments.types.is_empty()
                || !arguments.callables.is_empty()
                || !arguments.proofs.is_empty()
            {
                return Err(crate::reject(
                    id,
                    source,
                    "packed operation received unexpected generic arguments",
                ));
            }
            if arguments
                .values
                .iter()
                .all(|term| matches!(term, crate::read::applications::ValueArgument::Scalar(value) if !matches!(value, semantic_vocabulary::ScalarTerm::Value { .. })))
            {
                return Ok(None);
            }
            self.packed_integer_requirement(id, target)?
        } else {
            let mut sources = arguments.type_sources;
            // Scalar const binders remain rigid in the callee's own
            // `const_scope`; only non-scalar (structural/enum) const binders
            // substitute through `source_scope`.
            sources.extend(
                arguments
                    .const_sources
                    .iter()
                    .copied()
                    .filter(|(binder, _)| {
                        !self
                            .typed
                            .data_type_parameter_by_symbol(*binder)
                            .is_some_and(|parameter| {
                                matches!(
                                    parameter.kind,
                                    TypeParameterKind::Const { type_reference }
                                        | TypeParameterKind::Value { type_reference }
                                        if self.typed.primitive_type_reference(type_reference).is_some()
                                )
                            })
                    }),
            );
            sources.extend(
                arguments
                    .callables
                    .iter()
                    .filter(|(_, argument)| argument.type_reference.is_valid())
                    .map(|(binder, argument)| (*binder, argument.type_reference)),
            );
            self.application(
                id,
                target,
                ApplicationTypes::Machine(arguments.types, sources),
            )?
        };
        let mut callbacks = self.callable_application_arguments(
            id,
            callee,
            arguments.lexical_owner,
            &arguments.callables,
        )?;
        callbacks.extend(self.record_application_arguments(id, callee, &arguments.records)?);
        callbacks.sort_unstable_by_key(|argument| (argument.parameter, argument.requirement));
        let mut operands = self.const_operands(id, slots, &arguments.values, source)?;
        self.supply_array_extents(id, callee, &mut operands, source)?;
        let mut read = self.call_of_values(
            id,
            slots,
            (callee.into(), None),
            call.arguments,
            source,
            None,
            &operands,
            &arguments.const_sources,
            &arguments.lifetimes,
        )?;
        let ExpressionKind::Call {
            static_reach_arguments,
            proof_arguments,
            ..
        } = &mut read.kind
        else {
            return Err(identity(
                id,
                "generic callback arguments lost their exact invocation",
            ));
        };
        *static_reach_arguments = callbacks;
        *proof_arguments = arguments.proofs;
        Ok(Some(read))
    }

    /// The check form takes one extra scalar input per distinct computed
    /// length. Read it from the applied static array type. The callee's
    /// requirements still check its defining arithmetic at the call.
    fn supply_array_extents(
        &self,
        caller: MachineId,
        callee: MachineId,
        operands: &mut Vec<Expression>,
        source: SourceOrigin,
    ) -> Checked<()> {
        use terminal_psi::ArrayExtent;

        let Some(context) = self.machine_context(callee) else {
            return Ok(());
        };
        let extents = &context.open_extents;
        if extents.is_empty() || context.value_parameters != operands.len() + extents.len() {
            return Ok(());
        }
        let signature = self.machine_signature(callee)?;
        let first = signature
            .parameters
            .len()
            .checked_sub(context.value_parameters)
            .ok_or_else(|| identity(caller, "array extent inputs exceed the callee signature"))?;
        let (formals, lengths) = signature.parameters[first..].split_at(operands.len());
        let mut supplied = vec![None; extents.len()];
        for (operand, formal) in operands.iter().zip(formals) {
            let (Some(ValueType::Record(actual, ..)), ValueType::Record(expected, ..)) =
                (operand.result, *formal)
            else {
                continue;
            };
            let mut contributes = false;
            let compatible =
                self.array_argument_storage_matches(actual, expected, |actual, expected| {
                    if let (ArrayExtent::Literal(length), ArrayExtent::Parameter { owner, value }) =
                        (actual, expected)
                        && *owner == callee
                        && let Some(index) =
                            extents.iter().position(|extent| extent.value == *value)
                    {
                        contributes = true;
                        return supplied[index].get_or_insert(*length) == length;
                    }
                    // Ordinary const parameters are checked against their own
                    // operands by const_array_argument_agrees.
                    true
                });
            if contributes && !compatible {
                return Err(crate::reject(
                    caller,
                    source,
                    "static array arguments disagree with the computed array type",
                ));
            }
        }
        for (length, &carrier) in supplied.into_iter().zip(lengths) {
            let length = length.ok_or_else(|| {
                refuse_at(
                    caller,
                    Unserved::Call("computed array length without a closed static argument"),
                )
            })?;
            operands.push(Expression {
                call_context: None,
                kind: ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(
                    u128::from(length),
                )),
                result: Some(carrier),
                source,
            });
        }
        Ok(())
    }

    pub(super) fn const_operands(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        values: &[crate::read::applications::ValueArgument],
        source: SourceOrigin,
    ) -> Checked<Vec<Expression>> {
        let mut operands = Vec::with_capacity(values.len());
        for argument in values {
            let value = match argument {
                crate::read::applications::ValueArgument::Scalar(value) => value,
                crate::read::applications::ValueArgument::Structural { formal, carrier } => {
                    let index = slots
                        .iter()
                        .position(|slot| slot.symbol == *formal && slot.value_type == *carrier)
                        .ok_or_else(|| {
                            identity(id, "structural static argument has no matching caller slot")
                        })?;
                    operands.push(Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(index),
                        result: Some(*carrier),
                        source,
                    });
                    continue;
                }
                crate::read::applications::ValueArgument::StructuralCase { case, carrier } => {
                    operands.push(Expression {
                        call_context: None,
                        kind: ExpressionKind::Case {
                            mutable_omission: None,
                            case: *case,
                            fields: Vec::new(),
                            erased: Vec::new(),
                        },
                        result: Some(*carrier),
                        source,
                    });
                    continue;
                }
                crate::read::applications::ValueArgument::StructuralExpression {
                    expression,
                    carrier,
                } => {
                    operands.push(self.expression(id, slots, *expression, Some(*carrier))?);
                    continue;
                }
            };
            operands.push(self.scalar_term_operand(id, slots, value, source)?);
        }
        Ok(operands)
    }

    fn scalar_term_operand(
        &self,
        id: MachineId,
        slots: &[Slot],
        value: &semantic_vocabulary::ScalarTerm,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use crate::body::{Policy, Strict};
        use semantic_vocabulary::ScalarTerm;

        let scalar_type = value.scalar_type();
        let binary = |operation: Strict,
                      policy: Option<Policy>,
                      left: &ScalarTerm,
                      right: &ScalarTerm|
         -> Checked<ExpressionKind> {
            Ok(ExpressionKind::Strict {
                operation,
                policy,
                left: Box::new(self.scalar_term_operand(id, slots, left, source)?),
                right: Box::new(self.scalar_term_operand(id, slots, right, source)?),
            })
        };
        let kind = match value {
            ScalarTerm::Value { id: value, .. } => {
                let input = self
                    .const_scope
                    .iter()
                    .find(|input| {
                        input.value == *value
                            && input.owner == id
                            && input.scalar_type == scalar_type
                    })
                    .ok_or_else(|| identity(id, "const actual has no caller input"))?;
                let slot = slots
                    .iter()
                    .position(|slot| slot.symbol == input.symbol)
                    .ok_or_else(|| identity(id, "const actual has no caller slot"))?;
                ExpressionKind::Slot(slot)
            }
            ScalarTerm::Integer { value, .. } => ExpressionKind::Integer(*value),
            ScalarTerm::WideInteger { value, .. } => ExpressionKind::WideInteger(value.clone()),
            ScalarTerm::Boolean(value) => ExpressionKind::Boolean(*value),
            ScalarTerm::IeeeFloatLiteral(value) => ExpressionKind::Float(*value),
            ScalarTerm::Application { application, .. } => ExpressionKind::ScalarApplication {
                application: *application,
            },
            ScalarTerm::BooleanNot { operand } => ExpressionKind::Not(Box::new(
                self.scalar_term_operand(id, slots, operand, source)?,
            )),
            ScalarTerm::IntegerBitwiseNot { operand, .. } => ExpressionKind::BitwiseNot(Box::new(
                self.scalar_term_operand(id, slots, operand, source)?,
            )),
            ScalarTerm::IntegerWiden { operand, .. }
            | ScalarTerm::IntegerExactCast { operand, .. } => ExpressionKind::Cast(Box::new(
                self.scalar_term_operand(id, slots, operand, source)?,
            )),
            ScalarTerm::ExactIntegerAdd { left, right, .. } => {
                binary(Strict::Add, None, left, right)?
            }
            ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
                binary(Strict::Subtract, None, left, right)?
            }
            ScalarTerm::ExactIntegerMultiply { left, right, .. } => {
                binary(Strict::Multiply, None, left, right)?
            }
            ScalarTerm::ExactIntegerDivide { left, right, .. } => {
                binary(Strict::Divide, None, left, right)?
            }
            ScalarTerm::ExactIntegerRemainder { left, right, .. } => {
                binary(Strict::Remainder, None, left, right)?
            }
            ScalarTerm::ExactIntegerShiftLeft { value, count, .. } => {
                binary(Strict::ShiftLeft, None, value, count)?
            }
            ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
                binary(Strict::ShiftRight, None, value, count)?
            }
            ScalarTerm::WrappingIntegerAdd { left, right, .. } => {
                binary(Strict::Add, Some(Policy::Wrapping), left, right)?
            }
            ScalarTerm::WrappingIntegerSubtract { left, right, .. } => {
                binary(Strict::Subtract, Some(Policy::Wrapping), left, right)?
            }
            ScalarTerm::WrappingIntegerMultiply { left, right, .. } => {
                binary(Strict::Multiply, Some(Policy::Wrapping), left, right)?
            }
            ScalarTerm::WrappingIntegerDivide { left, right, .. } => {
                binary(Strict::Divide, Some(Policy::Wrapping), left, right)?
            }
            ScalarTerm::WrappingIntegerRemainder { left, right, .. } => {
                binary(Strict::Remainder, Some(Policy::Wrapping), left, right)?
            }
            ScalarTerm::WrappingIntegerShiftLeft { value, count, .. } => {
                binary(Strict::ShiftLeft, Some(Policy::Wrapping), value, count)?
            }
            ScalarTerm::WrappingIntegerShiftRight { value, count, .. } => {
                binary(Strict::ShiftRight, Some(Policy::Wrapping), value, count)?
            }
            ScalarTerm::SaturatingIntegerAdd { left, right, .. } => {
                binary(Strict::Add, Some(Policy::Saturating), left, right)?
            }
            ScalarTerm::SaturatingIntegerSubtract { left, right, .. } => {
                binary(Strict::Subtract, Some(Policy::Saturating), left, right)?
            }
            ScalarTerm::SaturatingIntegerMultiply { left, right, .. } => {
                binary(Strict::Multiply, Some(Policy::Saturating), left, right)?
            }
            ScalarTerm::SaturatingIntegerDivide { left, right, .. } => {
                binary(Strict::Divide, Some(Policy::Saturating), left, right)?
            }
            ScalarTerm::SaturatingIntegerRemainder { left, right, .. } => {
                binary(Strict::Remainder, Some(Policy::Saturating), left, right)?
            }
            ScalarTerm::IntegerBitwiseAnd { left, right, .. } => {
                binary(Strict::BitwiseAnd, None, left, right)?
            }
            ScalarTerm::IntegerBitwiseOr { left, right, .. } => {
                binary(Strict::BitwiseOr, None, left, right)?
            }
            ScalarTerm::IntegerBitwiseXor { left, right, .. } => {
                binary(Strict::BitwiseXor, None, left, right)?
            }
            ScalarTerm::BooleanEqual { left, right }
            | ScalarTerm::IntegerEqual { left, right, .. } => {
                binary(Strict::Equal, None, left, right)?
            }
            ScalarTerm::IntegerLessThan { left, right, .. } => {
                binary(Strict::Less, None, left, right)?
            }
            ScalarTerm::IntegerLessOrEqual { left, right, .. } => {
                binary(Strict::LessOrEqual, None, left, right)?
            }
            _ => {
                return Err(refuse_at(
                    id,
                    Unserved::Call("const actual is neither a literal nor an owned input"),
                ));
            }
        };
        Ok(Expression {
            call_context: None,
            kind,
            result: Some(ValueType::plain(scalar_type)),
            source,
        })
    }

    /// Bind either source form against its own authored occurrence. A generic
    /// body can invoke a rigid requirement or apply another declaration at its
    /// current parameters. Closed calls keep their selected static callback.
    pub(super) fn call_binding(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: StaticArgumentCall<'_>,
        source: SourceOrigin,
    ) -> Checked<CallBinding<'t>> {
        let invocation = self.static_invocation(call);
        let target = self
            .entered_machine(invocation.target)
            .unwrap_or(invocation.target);
        use language_core::sealed_intrinsics::{CompilerPrimitive, SealedIntrinsic};
        if let Some(SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuSupports(
            architecture,
        ))) = self.typed.sealed_callable(target)
        {
            if invocation.unsupported
                || invocation.runtime_receiver
                || invocation.has_evidence_arguments
            {
                return Err(crate::reject(
                    id,
                    source,
                    "CPU feature query requires a direct call",
                ));
            }
            self.direct_selection(
                id,
                invocation.target,
                invocation.selection,
                invocation.binding,
            )?;
            self.visible_to(id, target)?;
            self.applies_nothing(
                id,
                invocation.target,
                invocation.application,
                invocation.authored_arguments,
            )?;
            let feature =
                self.read_cpu_feature(id, target, architecture, invocation.arguments, source)?;
            return Ok(CallBinding::Generic(Expression {
                kind: self.shared.folded_cpu_support(feature).map_or(
                    ExpressionKind::CpuSupports(feature),
                    ExpressionKind::Boolean,
                ),
                result: Some(ValueType::plain(semantic_vocabulary::ScalarType::Boolean)),
                source,
                call_context: None,
            }));
        }
        if let Some(SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuHint(primitive))) =
            self.typed.sealed_callable(target)
        {
            if invocation.unsupported
                || invocation.runtime_receiver
                || invocation.has_evidence_arguments
            {
                return Err(crate::reject(
                    id,
                    source,
                    "cache operation requires a direct call",
                ));
            }
            self.direct_selection(
                id,
                invocation.target,
                invocation.selection,
                invocation.binding,
            )?;
            self.visible_to(id, target)?;
            self.applies_nothing(
                id,
                invocation.target,
                invocation.application,
                invocation.authored_arguments,
            )?;
            let signature = self.cache_memory_signature(id, target)?;
            let operands = self.read_primitive_loans(
                id,
                slots,
                target,
                &signature,
                invocation.arguments,
                source,
            )?;
            return Ok(CallBinding::Generic(Expression {
                kind: ExpressionKind::CpuHint {
                    primitive,
                    operands,
                },
                result: None,
                source,
                call_context: None,
            }));
        }
        if let Some(formed) = self.native_borrow(id, slots, &invocation, source)? {
            return Ok(CallBinding::Generic(formed));
        }
        if let Some(formed) = self.collection_primitive(id, slots, &invocation, source)? {
            return Ok(CallBinding::Generic(formed));
        }
        if let Some(formed) = self.activation_claim(id, slots, &invocation, source)? {
            return Ok(CallBinding::Generic(formed));
        }
        self.requirement_callbacks(id, invocation.target, invocation.application)?;
        if let Some(application) = self.theorem_application(id, slots, call, invocation, source)? {
            return Ok(CallBinding::Generic(application));
        }
        let build_selection = matches!(call, StaticArgumentCall::Expression(_, expression)
            if expression.build_selection.is_valid());
        let logical_header = self
            .entered_machine(invocation.target)
            .and_then(|target| self.typed.machine_by_symbol(target))
            .is_some_and(|machine| {
                self.typed
                    .machine_type_parameters(machine)
                    .iter()
                    .any(|parameter| {
                        matches!(
                            parameter.kind,
                            crate::source_state::data::TypeParameterKind::Proof { .. }
                        )
                    })
            });
        if (self.checking_generic_entry(id) || logical_header) && !build_selection {
            if let Some(read) = self.read_rigid_call(id, slots, invocation, source)? {
                return Ok(CallBinding::Generic(read));
            }
            if let StaticArgumentCall::Expression(_, expression) = call
                && let Some(read) =
                    self.applied_owner_method_call(id, slots, expression, &invocation, source)?
            {
                return Ok(CallBinding::Generic(read));
            }
            if let Some(read) = self.generic_application_call(id, slots, &invocation, source)? {
                return Ok(CallBinding::Generic(read));
            }
        }
        let packed_target = self
            .entered_machine(invocation.target)
            .unwrap_or(invocation.target);
        let is_atomic_fence = self
            .typed
            .machine_by_symbol(packed_target)
            .is_some_and(|m| {
                self.typed
                    .symbols
                    .sealed_declaration(packed_target, m.name.as_str())
                    == Some(
                        language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                            language_core::sealed_intrinsics::CompilerPrimitive::AtomicFence,
                        ),
                    )
            });
        // A specialized bodyless call is checked against its template by
        // the generic call path. Only original declarations have primitive
        // schemas. Share this classification across all three readers.
        let operation = if is_atomic_fence
            || self
                .typed
                .sealed_callable(packed_target)
                .is_some_and(|intrinsic| intrinsic.specializes_bodyless_header())
        {
            None
        } else {
            self.typed
                .compiler_primitive_schema(packed_target)
                .map_err(|_| identity(id, "operation has no complete authenticated schema"))?
                .map(|(operation, _)| operation)
        };
        if let Some(CompilerPrimitive::PackedInteger(primitive)) = operation {
            if matches!(call, StaticArgumentCall::Statement(_))
                || invocation.unsupported
                || invocation.runtime_receiver
            {
                return Err(crate::reject(
                    id,
                    source,
                    "packed operation must be called as a pure expression",
                ));
            }
            self.direct_selection(
                id,
                invocation.target,
                invocation.selection,
                invocation.binding,
            )?;
            let target = self.call_target_symbol(id, invocation.target)?;
            self.visible_to(id, target)?;
            let immediates = if primitive.immediates() == 0 {
                self.applies_nothing(
                    id,
                    invocation.target,
                    invocation.application,
                    invocation.authored_arguments,
                )?;
                Vec::new()
            } else {
                let caller = self.machine_symbol(id)?;
                let application = self.application_arguments(
                    id,
                    caller,
                    target,
                    invocation.application,
                    invocation.authored_arguments,
                )?;
                if !application.types.is_empty()
                    || !application.callables.is_empty()
                    || !application.proofs.is_empty()
                    || application.values.len() != primitive.immediates()
                {
                    return Err(crate::reject(
                        id,
                        source,
                        "packed operation received unexpected generic arguments",
                    ));
                }
                application
                    .values
                    .into_iter()
                    .map(|argument| match argument {
                        crate::read::applications::ValueArgument::Scalar(term) => Ok(term),
                        crate::read::applications::ValueArgument::Structural { .. }
                        | crate::read::applications::ValueArgument::StructuralCase { .. }
                        | crate::read::applications::ValueArgument::StructuralExpression {
                            ..
                        } => Err(crate::reject(
                            id,
                            source,
                            "packed operation immediate must be a scalar",
                        )),
                    })
                    .collect::<Checked<Vec<_>>>()?
            };
            let expr = self.packed_integer(
                id,
                slots,
                target,
                primitive,
                &immediates,
                invocation.arguments,
                source,
            )?;
            return Ok(CallBinding::Generic(expr));
        }
        if let Some(CompilerPrimitive::ScalarBit(primitive)) = operation {
            use language_core::sealed_intrinsics::ScalarBitPrimitive;
            use semantic_vocabulary::ScalarBitOperation;
            if matches!(call, StaticArgumentCall::Statement(_))
                || invocation.unsupported
                || invocation.runtime_receiver
            {
                return Err(crate::reject(
                    id,
                    source,
                    "scalar bit operation must be called as a pure expression",
                ));
            }
            self.direct_selection(
                id,
                invocation.target,
                invocation.selection,
                invocation.binding,
            )?;
            let target = self.call_target_symbol(id, invocation.target)?;
            self.visible_to(id, target)?;
            self.applies_nothing(
                id,
                invocation.target,
                invocation.application,
                invocation.authored_arguments,
            )?;
            let [argument] = invocation.arguments else {
                return Err(crate::reject(
                    id,
                    source,
                    "scalar bit operation expects exactly one argument",
                ));
            };
            let (operation, expected_bits) = match primitive {
                ScalarBitPrimitive::TrailingZerosU64 => (ScalarBitOperation::TrailingZeros, 64),
                ScalarBitPrimitive::TrailingZerosU32 => (ScalarBitOperation::TrailingZeros, 32),
                ScalarBitPrimitive::LeadingZerosU64 => (ScalarBitOperation::LeadingZeros, 64),
                ScalarBitPrimitive::LeadingZerosU32 => (ScalarBitOperation::LeadingZeros, 32),
                ScalarBitPrimitive::SwapBytesU64 => (ScalarBitOperation::SwapBytes, 64),
                ScalarBitPrimitive::SwapBytesU32 => (ScalarBitOperation::SwapBytes, 32),
            };
            let expected_type = ValueType::Scalar(
                semantic_vocabulary::ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        expected_bits,
                    )
                    .expect("fixed unsigned integer"),
                ),
                crate::body::Qualification::NONE,
            );
            let operand = self.expression(id, slots, *argument, Some(expected_type))?;
            if operand.result != Some(expected_type) {
                return Err(crate::reject(
                    id,
                    source,
                    format!("scalar bit operation expects unqualified u{expected_bits} operand"),
                ));
            }
            let expr = Expression {
                call_context: None,
                source,
                result: Some(expected_type),
                kind: ExpressionKind::IntegerBitOp {
                    operation,
                    operand: Box::new(operand),
                },
            };
            return Ok(CallBinding::Generic(expr));
        }
        if let Some(CompilerPrimitive::ByteWordAccess(primitive)) = operation {
            use language_core::sealed_intrinsics::ByteWordAccessPrimitive;
            let (is_store, bits) = match primitive {
                ByteWordAccessPrimitive::LoadU32Le => (false, 32u16),
                ByteWordAccessPrimitive::LoadU64Le => (false, 64u16),
                ByteWordAccessPrimitive::StoreU32Le => (true, 32u16),
                ByteWordAccessPrimitive::StoreU64Le => (true, 64u16),
            };
            if (!is_store && matches!(call, StaticArgumentCall::Statement(_)))
                || invocation.unsupported
                || invocation.runtime_receiver
            {
                return Err(crate::reject(
                    id,
                    source,
                    "byte word access requires a direct call",
                ));
            }
            self.direct_selection(
                id,
                invocation.target,
                invocation.selection,
                invocation.binding,
            )?;
            let target = self.call_target_symbol(id, invocation.target)?;
            self.visible_to(id, target)?;
            self.applies_nothing(
                id,
                invocation.target,
                invocation.application,
                invocation.authored_arguments,
            )?;
            let u64_type = ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .expect("u64 is valid"),
            ));
            let word_type = ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    bits,
                )
                .expect("fixed unsigned integer"),
            ));
            if is_store {
                let [bytes_arg, offset_arg, value_arg] = invocation.arguments else {
                    return Err(crate::reject(
                        id,
                        source,
                        "byte word store expects exactly three arguments",
                    ));
                };
                let base = self.expression(id, slots, *bytes_arg, None)?;
                let Some(ValueType::Record(storage_ty, _, _)) = base.result else {
                    return Err(crate::reject(
                        id,
                        base.source,
                        "byte word store expects a mutable byte slice",
                    ));
                };
                let is_mutable_bytes = match self.data_type(id, storage_ty)?.shape {
                    crate::body::StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(terminal_psi::StructuralAccess::MutableBorrow),
                        }
                        | terminal_psi::ByteSequenceCarrier::BoundedView {
                            access: Some(terminal_psi::StructuralAccess::MutableBorrow),
                            ..
                        },
                    ) => true,
                    // An incoming direct view draws permission from its formal.
                    crate::body::StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { access: None }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { access: None, .. },
                    ) => matches!(
                        base.kind,
                        ExpressionKind::Slot(slot)
                            if slots[slot].borrowed == Some(language_core::ReferenceAccess::Mutable)
                    ),
                    _ => false,
                };
                if !is_mutable_bytes {
                    return Err(crate::reject(
                        id,
                        base.source,
                        "byte word store expects a mutable byte slice (@mutable [u8])",
                    ));
                }
                let index = self.expression(id, slots, *offset_arg, Some(u64_type))?;
                if index.result != Some(u64_type) {
                    return Err(crate::reject(
                        id,
                        index.source,
                        "byte word store offset must be an unqualified u64",
                    ));
                }
                let value = self.expression(id, slots, *value_arg, Some(word_type))?;
                if value.result != Some(word_type) {
                    return Err(crate::reject(
                        id,
                        value.source,
                        format!("byte word store value must be an unqualified u{bits}"),
                    ));
                }
                let expr = Expression {
                    call_context: None,
                    source,
                    result: None,
                    kind: ExpressionKind::ByteWordStore {
                        base: Box::new(base),
                        index: Box::new(index),
                        value: Box::new(value),
                        bits,
                    },
                };
                return Ok(CallBinding::Generic(expr));
            } else {
                let [bytes_arg, offset_arg] = invocation.arguments else {
                    return Err(crate::reject(
                        id,
                        source,
                        "byte word load expects exactly two arguments",
                    ));
                };
                let base = self.expression(id, slots, *bytes_arg, None)?;
                let Some(ValueType::Record(storage_ty, _, _)) = base.result else {
                    return Err(crate::reject(
                        id,
                        base.source,
                        "byte word load expects a byte slice",
                    ));
                };
                let is_readable_bytes = matches!(
                    self.data_type(id, storage_ty)?.shape,
                    crate::body::StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(
                                terminal_psi::StructuralAccess::SharedBorrow
                                    | terminal_psi::StructuralAccess::MutableBorrow
                            ) | None
                        } | terminal_psi::ByteSequenceCarrier::BoundedView {
                            access: Some(
                                terminal_psi::StructuralAccess::SharedBorrow
                                    | terminal_psi::StructuralAccess::MutableBorrow
                            ) | None,
                            ..
                        } | terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                    )
                );
                if !is_readable_bytes {
                    return Err(crate::reject(
                        id,
                        base.source,
                        "byte word load expects a readable byte slice (@[u8])",
                    ));
                }
                let index = self.expression(id, slots, *offset_arg, Some(u64_type))?;
                if index.result != Some(u64_type) {
                    return Err(crate::reject(
                        id,
                        index.source,
                        "byte word load offset must be an unqualified u64",
                    ));
                }
                let expr = Expression {
                    call_context: None,
                    source,
                    result: Some(word_type),
                    kind: ExpressionKind::ByteWordLoad {
                        base: Box::new(base),
                        index: Box::new(index),
                        bits,
                    },
                };
                return Ok(CallBinding::Generic(expr));
            }
        }
        if let Some(primitive) =
            crate::source_state::AccessorPrimitive::from_declaration(self.typed, packed_target)
                .map_err(|error| crate::reject(id, source, error.message))?
        {
            if invocation.unsupported || invocation.runtime_receiver {
                return Err(crate::reject(
                    id,
                    source,
                    "placed accessor primitive requires a direct call",
                ));
            }
            self.direct_selection(
                id,
                invocation.target,
                invocation.selection,
                invocation.binding,
            )?;
            self.visible_to(id, packed_target)?;
            // Authenticate the two declared type arguments before the issued
            // receiver supplies the concrete accessor identity for this field.
            let bindings = self.application_bindings(
                id,
                self.machine_symbol(id)?,
                packed_target,
                invocation.application,
                invocation.authored_arguments,
            )?;
            let invalid = || {
                crate::reject(
                    id,
                    source,
                    "placed accessor requires Accessor<Value> and its exact value type",
                )
            };
            let [receiver, value] = bindings.parameters.as_array().ok_or_else(invalid)?;
            let bound_type = |symbol| match bindings.bindings.get(&symbol)?.value {
                crate::source_state::static_applications::StaticMachineBindingValue::Type(
                    reference,
                ) => Some(reference),
                _ => None,
            };
            let mut receiver_type = bound_type(receiver.symbol).ok_or_else(invalid)?;
            if let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } = self
                .typed
                .type_reference_table
                .type_reference(receiver_type)
            {
                receiver_type = self
                    .typed
                    .unique_data_definition_by_symbol(*symbol)
                    .and_then(|row| row.generic_instance)
                    .ok_or_else(invalid)?;
            }
            let value_type = bound_type(value.symbol).ok_or_else(invalid)?;
            let crate::source_state::types::TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } = self
                .typed
                .type_reference_table
                .type_reference(receiver_type)
            else {
                return Err(invalid());
            };
            let [element] = self
                .typed
                .type_reference_table
                .type_reference_handles(*arguments)
            else {
                return Err(invalid());
            };
            if self.typed.symbols.sealed_intrinsic(*base_symbol)
                != Some(language_core::sealed_intrinsics::SealedIntrinsic::PlacedAccessorTemplate)
                || self.typed.normalized_type_identity(*element)
                    != self.typed.normalized_type_identity(value_type)
            {
                return Err(invalid());
            }
            let declared_value = self.value_type(id, value_type)?;
            let expr = self.accessor_primitive_call(
                id,
                slots,
                primitive,
                declared_value,
                invocation.arguments,
                source,
            )?;
            return Ok(CallBinding::Generic(expr));
        }
        self.check_resident_storage(id, &invocation, source)?;
        self.applies_nothing(
            id,
            invocation.target,
            invocation.application,
            invocation.authored_arguments,
        )?;
        let (authored, binding) =
            self.static_machine_target(id, invocation.target, invocation.binder)?;
        let caller = self.machine_symbol(id)?;
        let member = self
            .typed
            .source_conformance_call_member(caller, call)
            .map_err(|reason| identity(id, reason))?;
        let declaration = member
            .filter(|selected| selected.row.realization_state == authored)
            .map_or(authored, |selected| selected.row.requirement);
        self.direct_selection(id, declaration, invocation.selection, invocation.binding)?;
        let named = member
            .map(|selected| self.named_call_target(id, call, selected))
            .transpose()?;
        let forwarded = if binding.is_some() {
            Vec::new()
        } else {
            self.forwarded_machine_binders(id, invocation.target, invocation.application)?
        };
        Ok(CallBinding::Closed {
            reach: binding,
            forwarded,
            named,
        })
    }

    pub(super) fn theorem_application(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: StaticArgumentCall<'_>,
        invocation: StaticInvocation<'_>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if self
            .typed
            .proof_parameter_contract(invocation.target)
            .is_none()
        {
            return Ok(None);
        }
        let foreign = |reason| identity(id, reason);
        if self.theorem_parameters.len() != self.theorem_parameter_sources.len() {
            return Err(foreign(
                "logical application lost its complete header correspondence",
            ));
        }
        let mut parameters = self
            .theorem_parameters
            .iter()
            .zip(&self.theorem_parameter_sources)
            .filter(|(parameter, source)| {
                parameter.machine == id && source.binder == invocation.target
            });
        let (parameter, prepared) = parameters.next().ok_or_else(|| {
            foreign("logical parameter is outside the current declaration's exact header")
        })?;
        if parameters.next().is_some() {
            return Err(foreign(
                "logical parameter has ambiguous header correspondence",
            ));
        }
        let proof_position = parameter.proof_position;
        let inputs = prepared.inputs.clone();
        let acknowledgement = match call {
            StaticArgumentCall::Statement(call) => call.operational_acknowledgement,
            StaticArgumentCall::Expression(_, call) => call.operational_acknowledgement,
        };
        if invocation.unsupported
            || invocation.runtime_receiver
            || acknowledgement != Default::default()
            || invocation.arguments.len() != inputs.len()
        {
            return Err(crate::reject(
                id,
                source,
                "logical application carries an executable feature or another argument telescope",
            ));
        }
        // `Step::<inner>(n)` gives the contract's own proof parameters their
        // proofs, bound in the retained application below.
        let given = parameter.contract.proof_parameters.len();
        if invocation.authored_arguments.len() != given {
            return Err(crate::reject(
                id,
                source,
                "logical application needs one proof for each of its contract's own proof parameters",
            ));
        }
        if given != 0 && !invocation.application.is_valid() {
            return Err(foreign(
                "logical application lost its retained proof-parameter application",
            ));
        }
        let mut instantiation = Vec::with_capacity(given);
        if invocation.selection.is_none() && invocation.binding.is_none() {
            return Err(foreign(
                "logical application has no exact authored selection",
            ));
        }
        self.direct_selection(
            id,
            invocation.target,
            invocation.selection,
            invocation.binding,
        )?;
        if invocation.application.is_valid() {
            let table = &self.typed.expression_table;
            if !table.static_machine_application_is_valid(invocation.application) {
                return Err(foreign(
                    "logical application has a stale source application",
                ));
            }
            let application = table.static_machine_application(invocation.application);
            let caller = self.machine_symbol(id)?;
            if (caller != application.lexical_owner
                && self
                    .typed
                    .machine_by_own_or_state_symbol(application.lexical_owner)
                    .map(|machine| machine.symbol)
                    != Some(caller))
                || application.registration_operation != invocation.target
                || (given == 0 && !application.arguments.is_empty())
                || !application.selected_machine_arguments.is_empty()
                || !application.input_selections.is_empty()
                || (given == 0 && !application.bindings.is_empty())
                || !application.lifetime_bindings.is_empty()
                || application.conformance_selection.is_some()
                || application.callable_contract_source.is_valid()
            {
                return Err(foreign(
                    "logical application retains another owner, selection or static argument",
                ));
            }
            if given != 0 {
                // Each of the contract's own proof binders, in its header
                // order, has exactly one explicit proof, written in that
                // order and read as a proof argument is, one level deep.
                // The application binds none of them as a call would.
                let contract = self
                    .typed
                    .proof_parameter_contract(invocation.target)
                    .ok_or_else(|| foreign("logical application has no declared contract"))?;
                let binders = self
                    .typed
                    .data_type_parameters
                    .span_or_empty(contract.type_parameters);
                if binders.len() != given
                    || !table
                        .static_machine_application_bindings(invocation.application)
                        .is_empty()
                {
                    return Err(foreign(
                        "logical application needs one proof for each of its contract's own proof parameters",
                    ));
                }
                for inner in invocation.authored_arguments {
                    instantiation.push(self.theorem_source(id, inner)?);
                }
            }
        }
        // A record input is one subject for each of its scalar fields: the
        // record formal it names, read at each field's path.
        let mut arguments = Vec::new();
        let mut fields = Vec::new();
        let mut sums = Vec::new();
        for (argument, input) in invocation.arguments.iter().zip(inputs) {
            match input {
                TheoremInput::Scalar(scalar) => {
                    let expected = ValueType::plain(scalar);
                    let expression = self.expression(id, slots, *argument, Some(expected))?;
                    if expression.result.and_then(ValueType::scalar) != Some(scalar) {
                        return Err(self.mistyped(
                            id,
                            expression.source,
                            crate::read::rejections::Destination::Parameter,
                            Some(expected),
                            expression.result,
                            "logical subject has another fixed scalar carrier",
                        ));
                    }
                    if expression.result != Some(expected)
                        || !matches!(
                            expression.kind,
                            ExpressionKind::Integer(_)
                                | ExpressionKind::WideInteger(_)
                                | ExpressionKind::Boolean(_)
                                | ExpressionKind::Slot(_)
                        )
                    {
                        return Err(refuse_at(
                            id,
                            Unserved::Call(
                                "logical subject is not a plain literal or owned scalar input",
                            ),
                        ));
                    }
                    arguments.push(expression);
                    fields.push(Vec::new());
                }
                // A sum subject is one whole value: a named sum of this
                // machine, a formal or one it establishes, whose case and
                // payloads are read at the edge.
                TheoremInput::Sum(sum) => {
                    let expression = self.expression(id, slots, *argument, None)?;
                    if !matches!(expression.result, Some(ValueType::Record(own, _, _)) if own == sum)
                    {
                        return Err(self.mistyped(
                            id,
                            expression.source,
                            crate::read::rejections::Destination::Parameter,
                            Some(ValueType::record(sum)),
                            expression.result,
                            "logical sum subject differs from its declared sum type",
                        ));
                    }
                    require_plain_theorem_slot(
                        id,
                        slots,
                        expression.result,
                        &expression,
                        "logical sum subject is not a named sum of the applying machine",
                    )?;
                    sums.push(expression);
                }
                TheoremInput::Record { record, leaves } => {
                    let expression = self.expression(id, slots, *argument, None)?;
                    if !matches!(expression.result, Some(ValueType::Record(own, _, _)) if own == record)
                    {
                        return Err(self.mistyped(
                            id,
                            expression.source,
                            crate::read::rejections::Destination::Parameter,
                            Some(ValueType::record(record)),
                            expression.result,
                            "logical data subject differs from its declared record type",
                        ));
                    }
                    // `p.inner` names the record stored at that path of the
                    // record formal `p`: each subject is read beneath it.
                    let subject_result = expression.result;
                    let (root, prefix) = self.record_formal_path(id, expression)?;
                    require_plain_theorem_slot(
                        id,
                        slots,
                        subject_result,
                        &root,
                        "logical data subject is not a named record formal",
                    )?;
                    for (path, _) in leaves {
                        arguments.push(root.clone());
                        fields.push(prefix.iter().copied().chain(path).collect());
                    }
                }
            }
        }
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::TheoremApplication {
                source: terminal_psi::TheoremSource::Formal(proof_position),
                arguments,
                fields,
                sums,
                instantiation,
            },
            result: None,
            source,
        }))
    }

    /// The named record beneath a chain of field projections of plain
    /// records, and the path of those fields from it, outermost first.
    pub(super) fn record_formal_path(
        &self,
        id: MachineId,
        mut expression: Expression,
    ) -> Checked<(
        Expression,
        Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
    )> {
        let mut path = Vec::new();
        while let ExpressionKind::Field { base, field } = expression.kind {
            let Some(ValueType::Record(record, Qualification::NONE, _)) = base.result else {
                return Err(refuse_at(
                    id,
                    Unserved::Expression("logical data subject is a field of another carrier"),
                ));
            };
            let declared = self.data_type(id, record)?;
            let crate::StorageShape::Record(declared) = &declared.shape else {
                return Err(identity(
                    id,
                    "logical data subject is a field of another carrier",
                ));
            };
            let field = declared
                .get(field)
                .ok_or_else(|| identity(id, "logical data subject names no declared field"))?;
            path.push(semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                field.id,
            ));
            expression = *base;
        }
        path.reverse();
        Ok((expression, path))
    }
}

fn require_plain_theorem_slot(
    id: MachineId,
    slots: &[Slot],
    subject_result: Option<ValueType>,
    root: &Expression,
    what: &'static str,
) -> Checked<()> {
    let plain = matches!(
        subject_result,
        Some(ValueType::Record(_, Qualification::NONE, _))
    );
    let named = matches!(root.kind, ExpressionKind::Slot(slot)
        if slots.get(slot).is_some_and(|held| !held.erased && held.borrowed.is_none()));
    if !(plain && named) {
        return Err(refuse_at(id, Unserved::Call(what)));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::body::{Policy, RecordField, RecordType};
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::expression::StaticMachineArgument;
    use crate::source_state::signature::StateSignature;
    use crate::source_state::static_applications::{
        StaticMachineBinding, StaticMachineBindingValue,
    };
    use crate::source_state::types::TypeReferenceHandle;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::{
        IeeeFloatFormat, IntegerSign, IntegerType, IntegerValue, ScalarTerm, ScalarType,
        StructuralFieldId, StructuralTypeId, ValueId,
    };
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    fn machine_id(raw: u64) -> MachineId {
        MachineId::new(raw).expect("nonzero machine id")
    }

    fn unpositioned() -> SourceOrigin {
        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent)
    }

    #[test]
    fn bound_scalar_values_and_operands_classify_handoffs_and_unsupported_carriers() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = builder.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("caller")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("N")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("M")),
            ],
        );
        let caller = decls.handle_at(0);
        let n_param = decls.handle_at(1);
        let m_param = decls.handle_at(2);

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let stale_ref = TypeReferenceHandle::from_parts(999, 1);
        let stale_app = StaticMachineApplicationHandle::from_parts(999, 1);
        let dup_app = typed.expression_table.retain_static_machine_application(
            caller,
            Default::default(),
            &[],
        );
        typed
            .expression_table
            .set_static_machine_application_bindings(
                dup_app,
                &[
                    StaticMachineBinding {
                        parameter: n_param,
                        value: StaticMachineBindingValue::Const(stale_ref),
                    },
                    StaticMachineBinding {
                        parameter: n_param,
                        value: StaticMachineBindingValue::Const(stale_ref),
                    },
                ],
            );

        let program = Program::new(&typed, false);
        let id = machine_id(1);
        let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        let u64_ty = ScalarType::Integer(u64_int);

        // Positive: scalar literal operand lowers cleanly.
        let lit = ScalarTerm::Integer {
            scalar_type: u64_int,
            value: IntegerValue::Unsigned(7),
        };
        let lowered = program
            .scalar_term_operand(id, &[], &lit, unpositioned())
            .expect("integer literal scalar term lowers");
        assert!(matches!(
            lowered.kind,
            ExpressionKind::Integer(IntegerValue::Unsigned(7))
        ));

        // ForeignIdentity: incomplete binding tuple, repeated binder, and stale reference.
        let incomplete = program
            .bound_scalar_values_in_scope(id, &[(n_param, u64_ty)], dup_app, false)
            .expect_err("incomplete binding tuple must be refused");
        assert_eq!(incomplete.reason, RefusalReason::ForeignIdentity);

        let repeated = program
            .bound_scalar_values_in_scope(
                id,
                &[(n_param, u64_ty), (m_param, u64_ty)],
                dup_app,
                false,
            )
            .expect_err("repeated binder must be refused");
        assert_eq!(repeated.reason, RefusalReason::ForeignIdentity);

        let missing_ref = program
            .bound_scalar_value(id, u64_ty, stale_ref, false)
            .expect_err("stale type reference must be refused");
        assert_eq!(missing_ref.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: stale application handle in static_value_arguments.
        let stale = program
            .static_value_arguments(id, &[], caller, stale_app, &[], false)
            .expect_err("stale method application must be refused");
        assert_eq!(stale.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: missing caller input for scalar value term.
        let missing_input = program
            .scalar_term_operand(
                id,
                &[],
                &ScalarTerm::value(ValueId::new(1).expect("nonzero"), u64_ty),
                unpositioned(),
            )
            .expect_err("missing caller input must be refused");
        assert_eq!(missing_input.reason, RefusalReason::ForeignIdentity);

        // Retained Unsupported: unsupported scalar carrier and non-affine const expression.
        let float_arg = StaticMachineArgument::default();
        let unsupported_carrier = program
            .bound_scalar_value(
                id,
                ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
                &float_arg,
                false,
            )
            .expect_err("float scalar value parameter remains unsupported");
        assert_eq!(unsupported_carrier.reason, RefusalReason::Unsupported);

        let wrapping = program
            .scalar_term_operand(
                id,
                &[],
                &ScalarTerm::WrappingIntegerAdd {
                    scalar_type: u64_int,
                    left: Box::new(lit.clone()),
                    right: Box::new(lit),
                },
                unpositioned(),
            )
            .expect("wrapping const expression lowers to strict wrapping operation");
        assert!(matches!(
            wrapping.kind,
            ExpressionKind::Strict {
                operation: crate::body::Strict::Add,
                policy: Some(crate::body::Policy::Wrapping),
                ..
            }
        ));

        let unsupported_term = program
            .scalar_term_operand(
                id,
                &[],
                &ScalarTerm::StructuralRead {
                    root: semantic_vocabulary::PlaceId::new(1).expect("nonzero"),
                    path: Vec::new(),
                    scalar_type: u64_ty,
                },
                unpositioned(),
            )
            .expect_err("structural read cannot be lowered as a pure const actual");
        assert_eq!(unsupported_term.reason, RefusalReason::Unsupported);
    }

    #[test]
    fn callback_bindings_rigid_and_record_paths_classify_handoffs_violations_and_features() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = builder.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("caller")),
                (SymbolKind::MachineParameter, SymbolNameRef::Static("F")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            ],
        );
        let caller = decls.handle_at(0);
        let callback = decls.handle_at(1);
        let t_param = decls.handle_at(2);

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let param_span = typed.data_type_parameters.insert_many([TypeParameter {
            name: "T".into(),
            symbol: t_param,
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        }]);
        let req = StateSignature {
            symbol: callback,
            type_parameters: param_span,
            ..Default::default()
        };

        let mut program = Program::new(&typed, false);
        let id = machine_id(1);

        // ForeignIdentity: static_machine_target with unmapped machine owner.
        let no_owner = program
            .static_machine_target(id, caller, callback)
            .expect_err("unmapped machine owner must be refused");
        assert_eq!(no_owner.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: static_argument_selections when authored selection is missing.
        let missing_selection = program
            .static_argument_selections(
                id,
                &StaticMachineArgument {
                    symbol: caller,
                    authored_selection: None,
                    ..Default::default()
                },
            )
            .expect_err("missing authored selection must be refused");
        assert_eq!(missing_selection.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity: retain_forwarded_binders on non-call expression.
        let non_call = Expression {
            call_context: None,
            kind: ExpressionKind::Boolean(true),
            result: Some(ValueType::plain(ScalarType::Boolean)),
            source: unpositioned(),
        };
        let bad_forwarded = program
            .retain_forwarded_binders(id, non_call, vec![(0, 0)])
            .expect_err("non-call forwarded binders must be refused");
        assert_eq!(bad_forwarded.reason, RefusalReason::ForeignIdentity);

        // Violation vs ForeignIdentity in callable_parameter_arguments.
        let missing_args = program
            .callable_parameter_arguments(
                id,
                callback,
                &req,
                StaticMachineApplicationHandle::invalid(),
                &[],
                unpositioned(),
            )
            .err()
            .expect("missing static arguments must be rejected as Violation");
        assert_eq!(missing_args.reason, RefusalReason::Violation);

        let stale_app = program
            .callable_parameter_arguments(
                id,
                callback,
                &req,
                StaticMachineApplicationHandle::from_parts(999, 1),
                &[],
                unpositioned(),
            )
            .err()
            .expect("stale application handle must be refused as ForeignIdentity");
        assert_eq!(stale_app.reason, RefusalReason::ForeignIdentity);

        // ForeignIdentity vs retained Unsupported in record_formal_path.
        let record_id = StructuralTypeId::new(1).expect("nonzero");
        program.records = arena::IdTable::from_rows([(
            record_id,
            RecordType {
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "Pair".into(),
                shape: crate::StorageShape::Record(vec![RecordField {
                    id: StructuralFieldId::new(1).expect("nonzero"),
                    identity: "x".into(),
                    value_type: ValueType::plain(ScalarType::Boolean),
                    byte_predicates: Default::default(),
                }]),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
        )])
        .expect("dense record table");
        let bad_field = Expression {
            call_context: None,
            kind: ExpressionKind::Field {
                base: Box::new(Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(0),
                    result: Some(ValueType::record(record_id)),
                    source: unpositioned(),
                }),
                field: 5,
            },
            result: Some(ValueType::plain(ScalarType::Boolean)),
            source: unpositioned(),
        };
        let oob = program
            .record_formal_path(id, bad_field)
            .expect_err("out-of-bounds field must be refused as ForeignIdentity");
        assert_eq!(oob.reason, RefusalReason::ForeignIdentity);

        let qualified_base = Expression {
            call_context: None,
            kind: ExpressionKind::Field {
                base: Box::new(Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(0),
                    result: Some(ValueType::Record(
                        record_id,
                        Qualification::of_policy(Policy::Wrapping),
                        Default::default(),
                    )),
                    source: unpositioned(),
                }),
                field: 0,
            },
            result: Some(ValueType::plain(ScalarType::Boolean)),
            source: unpositioned(),
        };
        let qualified = program
            .record_formal_path(id, qualified_base)
            .expect_err("qualified record field remains Unsupported");
        assert_eq!(qualified.reason, RefusalReason::Unsupported);
    }

    #[test]
    fn callable_parameter_binding_mismatch_is_foreign_and_theorem_carrier_mismatch_is_violation() {
        use crate::source_state::expression::{
            ExpressionNode, TableCallExpression, TableUnaryExpression, UnaryOperator,
        };
        use crate::source_state::machine::Machine;
        use crate::source_state::state::State;
        use crate::source_state::types::TypeReferenceNode;

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = builder.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("caller")),
                (SymbolKind::State, SymbolNameRef::Static("entry")),
                (SymbolKind::MachineParameter, SymbolNameRef::Static("F")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("Proof")),
            ],
        );
        let caller = decls.handle_at(0);
        let entry = decls.handle_at(1);
        let callback = decls.handle_at(2);
        let t_param = decls.handle_at(3);
        let proof_param = decls.handle_at(4);

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let states = typed.machine_states.insert_many([State {
            symbol: entry,
            ..Default::default()
        }]);
        let proof_contract = StateSignature {
            symbol: proof_param,
            ..Default::default()
        };
        let caller_params = typed.data_type_parameters.insert_many([TypeParameter {
            name: "Proof".into(),
            symbol: proof_param,
            kind: TypeParameterKind::Proof {
                contract: Box::new(proof_contract),
            },
            bounds: Default::default(),
        }]);
        typed.push_machine(Machine {
            symbol: caller,
            states,
            type_parameters: caller_params,
            ..Default::default()
        });
        let param_span = typed.data_type_parameters.insert_many([TypeParameter {
            name: "T".into(),
            symbol: t_param,
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        }]);
        let req = StateSignature {
            symbol: callback,
            type_parameters: param_span,
            ..Default::default()
        };
        let dummy_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        let mismatch_app = typed.expression_table.retain_static_machine_application(
            caller,
            Default::default(),
            &[StaticMachineArgument::default()],
        );
        typed
            .expression_table
            .static_machine_application_mut(mismatch_app)
            .binding_declaration = callback;
        typed
            .expression_table
            .set_static_machine_application_bindings(
                mismatch_app,
                &[StaticMachineBinding {
                    parameter: t_param,
                    value: StaticMachineBindingValue::Const(dummy_ref),
                }],
            );

        let bool_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let not_expr = typed
            .expression_table
            .insert(ExpressionNode::Unary(TableUnaryExpression {
                operator: UnaryOperator::LogicalNot,
                operand: bool_expr,
            }));
        let occ = typed
            .record_resolved_authored_declaration_selection_once(
                Default::default(),
                crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
                crate::declaration_selection::AuthoredDeclarationSelectionKind::Call,
                proof_param,
            )
            .expect("resolved occurrence");

        let mut program = Program::new(&typed, false);
        let id = machine_id(1);
        program.symbols = arena::IdTable::from_rows([(id, caller)]).expect("dense machine symbols");

        // Mismatched binding value kind for Type parameter -> ForeignIdentity.
        let mismatch = program
            .callable_parameter_arguments(id, callback, &req, mismatch_app, &[], unpositioned())
            .err()
            .expect("Type parameter bound to Const must be ForeignIdentity");
        assert_eq!(mismatch.reason, RefusalReason::ForeignIdentity);

        // Theorem application: wrong scalar carrier -> Violation; non-literal matching carrier -> Unsupported.
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"));
        program
            .theorem_parameters
            .push(terminal_psi::TheoremParameter {
                machine: id,
                proof_position: 0,
                contract: terminal_psi::TheoremContract {
                    parameters: Vec::new(),
                    data_subjects: Vec::new(),
                    proof_parameters: Vec::new(),
                    requires: Vec::new(),
                    ensures: Vec::new(),
                },
            });
        program
            .theorem_parameter_sources
            .push(crate::read::theorems::PreparedTheoremParameter {
                binder: proof_param,
                source_position: 0,
                carrier_key: Vec::new(),
                inputs: vec![TheoremInput::Scalar(u64_ty)],
            });
        let wrong_carrier_call = TableCallExpression {
            target_symbol: proof_param,
            authored_call_selection: Some(occ),
            ..Default::default()
        };
        let wrong_invocation = StaticInvocation {
            target: proof_param,
            binder: SymbolHandle::invalid(),
            application: StaticMachineApplicationHandle::invalid(),
            authored_arguments: &[],
            arguments: &[bool_expr],
            selection: Some(occ),
            binding: None,
            unsupported: false,
            conflicting_metadata: false,
            has_evidence_arguments: false,
            runtime_receiver: false,
            receiver: None,
        };
        let carrier_err = program
            .theorem_application(
                id,
                &[],
                StaticArgumentCall::Expression(ExpressionHandle::invalid(), &wrong_carrier_call),
                wrong_invocation,
                unpositioned(),
            )
            .expect_err("bool passed to u64 theorem input must reject as Violation");
        assert_eq!(carrier_err.reason, RefusalReason::Violation);

        program.theorem_parameter_sources[0].inputs =
            vec![TheoremInput::Scalar(ScalarType::Boolean)];
        let compound_invocation = StaticInvocation {
            arguments: &[not_expr],
            ..wrong_invocation
        };
        let compound_err = program
            .theorem_application(
                id,
                &[],
                StaticArgumentCall::Expression(ExpressionHandle::invalid(), &wrong_carrier_call),
                compound_invocation,
                unpositioned(),
            )
            .expect_err("compound bool expression in theorem input remains Unsupported");
        assert_eq!(compound_err.reason, RefusalReason::Unsupported);
    }
}
