use super::*;
use crate::StorageShape;
use semantic_vocabulary::ValueId;

impl Program<'_> {
    pub(in crate::read) fn clause_term(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        mut usage: ClauseUse<'_>,
    ) -> Checked<ClauseTerm> {
        let typed = self.typed;
        let table = &typed.expression_table;
        let unavailable = |what| refuse_at(id, Unserved::Contract(what));
        let identity = |what| crate::publication::identity(id, what);
        if !expression.is_valid() {
            return Err(identity("missing term"));
        }
        let origin = SourceOrigin::of(table.source_span(expression));
        let violation = |what: &str| reject(id, origin, what);
        // A parameter of a named proposition being read is the argument
        // written for it where the proposition was applied, in every use: an
        // operand with or without an expected type, a scalar, or a place.
        if let ExpressionNode::Name(path) = table.expression(expression)
            && !path.static_application.is_valid()
            && !path.reserved_result_of.is_valid()
            && table.name_path_members(path.members).len() == 1
            && let Some((position, actual)) = self.proposition_argument(path.symbol)
        {
            return self.in_argument_scope(scope, position, |program, scope| {
                program.clause_term(id, scope, actual, usage)
            });
        }
        if let ExpressionNode::SavedSubject(saved) = table.expression(expression)
            && let Some(subject) = self.contract_match_value_subject(id, scope, saved)?
        {
            return self.clause_term(id, scope, subject, usage);
        }
        if let ExpressionNode::Block(block) = table.expression(expression) {
            return self.read_clause_block(
                id,
                scope,
                block,
                origin,
                "a contract block used as a term must end with a value expression",
                |program, block_scope, tail| program.clause_term(id, block_scope, tail, usage),
            );
        }
        if let ExpressionNode::Match(matched) = table.expression(expression) {
            let mut slot = Some(usage);
            if let Some(term) = self.unconditional_contract_match_term(
                id,
                scope,
                expression,
                matched,
                |program, arm_value| {
                    program.clause_term(
                        id,
                        scope,
                        arm_value,
                        slot.take().expect("unconditional arm runs once"),
                    )
                },
            )? {
                return Ok(term);
            }
            usage = slot.expect("usage preserved when match is conditional");
        }

        let build_zero = |program: &mut Self,
                          root_ty: ValueType,
                          zero_origin: SourceOrigin|
         -> Checked<ClauseTerm> {
            use semantic_vocabulary::{
                IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType, IntegerValue,
                IntegerWidth,
            };
            enum Frame {
                Build(ValueType),
                Finish(ValueType, usize),
            }
            let mut work = vec![Frame::Build(root_ty)];
            let mut built: Vec<ClauseTerm> = Vec::new();
            while let Some(frame) = work.pop() {
                match frame {
                    Frame::Finish(ty, count) => {
                        let start = built.len() - count;
                        let children = built.split_off(start);
                        built.push(ClauseTerm::Constructed(ty, children));
                    }
                    Frame::Build(ty) => {
                        program.zero_established(id, ty, None, zero_origin)?;
                        if !ty.qualification().domains.is_empty() {
                            return Err(reject(
                                id,
                                zero_origin,
                                "zero-established value in a domain that must be established",
                            ));
                        }
                        match ty {
                            ValueType::Scalar(ScalarType::Boolean, _) => {
                                built.push(ClauseTerm::Scalar(ScalarTerm::Boolean(false), ty));
                            }
                            ValueType::Scalar(ScalarType::Integer(integer), _) => {
                                let term = match integer.width() {
                                    Some(IntegerWidth::Parameter(_)) => {
                                        let u64_int = IntegerType::width_binder();
                                        ScalarTerm::integer_exact_cast(
                                            u64_int,
                                            integer,
                                            ScalarTerm::Integer {
                                                value: IntegerValue::Unsigned(0),
                                                scalar_type: u64_int,
                                            },
                                        )
                                        .map_err(|_| {
                                            identity("parametric zero integer cast failed")
                                        })?
                                    }
                                    Some(IntegerWidth::Bits(_)) | None => ScalarTerm::Integer {
                                        value: match integer.sign() {
                                            IntegerSign::Signed => IntegerValue::Signed(0),
                                            IntegerSign::Unsigned => IntegerValue::Unsigned(0),
                                        },
                                        scalar_type: integer,
                                    },
                                };
                                built.push(ClauseTerm::Scalar(term, ty));
                            }
                            ValueType::Scalar(ScalarType::IeeeFloat(format), _) => {
                                let literal = match format {
                                    IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(0),
                                    IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(0),
                                };
                                built.push(ClauseTerm::Scalar(
                                    ScalarTerm::IeeeFloatLiteral(literal),
                                    ty,
                                ));
                            }
                            ValueType::Record(record, Qualification::NONE, regions) => {
                                let data = program.data_type(id, record)?;
                                if !data.requires.is_empty() || !data.erased.is_empty() {
                                    return Err(unavailable(
                                        "zero value of data with standing requirements or erased fields in a clause",
                                    ));
                                }
                                match &data.shape {
                                    StorageShape::Record(fields) => {
                                        let declared: Vec<ValueType> =
                                            fields.iter().map(|field| field.value_type).collect();
                                        let substitution =
                                            program.field_regions(id, record, regions)?;
                                        work.push(Frame::Finish(ty, declared.len()));
                                        for field_type in declared.into_iter().rev() {
                                            let field_type =
                                                program.substitute(field_type, &substitution);
                                            work.push(Frame::Build(field_type));
                                        }
                                    }
                                    StorageShape::FixedArray {
                                        element,
                                        qualification,
                                        length: terminal_psi::ArrayExtent::Literal(length),
                                    } => {
                                        let (element, qualification, length) =
                                            (*element, *qualification, *length);
                                        if !qualification.domains.is_empty() {
                                            return Err(reject(
                                                id,
                                                zero_origin,
                                                "zero-established value in a domain that must be established",
                                            ));
                                        }
                                        const MAX_WHOLE_ZERO_ARRAY_ELEMENTS: u64 = 64;
                                        if length > MAX_WHOLE_ZERO_ARRAY_ELEMENTS {
                                            return Err(unavailable(
                                                "large zero array value used whole in a clause",
                                            ));
                                        }
                                        let element_type = crate::read::places::with_regions(
                                            program.storage_value_type(
                                                id,
                                                element,
                                                qualification,
                                            )?,
                                            regions,
                                        );
                                        work.push(Frame::Finish(ty, length as usize));
                                        for _ in 0..length {
                                            work.push(Frame::Build(element_type));
                                        }
                                    }
                                    _ => {
                                        return Err(unavailable(
                                            "zero value of an unsupported type in a clause",
                                        ));
                                    }
                                }
                            }
                            _ => {
                                return Err(unavailable(
                                    "zero value of an unsupported type in a clause",
                                ));
                            }
                        }
                    }
                }
            }
            Ok(built.pop().expect("build_zero produces one term"))
        };

        // A constructed term forms every declared field under the callee's
        // argument bindings. The called machine checks the record invariant.
        if let ClauseUse::Value(Some(expected)) = usage {
            if let Some(scalar) = expected.scalar() {
                let (value, ty) = self
                    .clause_term(id, scope, expression, ClauseUse::Scalar(Some(scalar)))?
                    .scalar(id)?;
                if !self.agrees(Some(expected), Some(ty)) {
                    return Err(violation(
                        "called machine's body differs from its result type",
                    ));
                }
                return Ok(ClauseTerm::Scalar(value, ty));
            }
            let ValueType::Record(record, Qualification::NONE, regions) = expected else {
                return Err(unavailable(
                    "called machine in a clause returns an unsupported record type",
                ));
            };
            let literal = match table.expression(expression) {
                ExpressionNode::Call(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Indexed(_) => {
                    let returned =
                        self.clause_term(id, scope, expression, ClauseUse::Value(None))?;
                    if !matches!(&returned, ClauseTerm::Constructed(actual, _) if self.agrees(Some(expected), Some(*actual)))
                    {
                        return Err(violation(
                            "called machine's body differs from its record result",
                        ));
                    }
                    return Ok(returned);
                }
                ExpressionNode::ArrayLiteral(elements) => {
                    let (element, qualification, length) = match self.data_type(id, record)?.shape {
                        StorageShape::FixedArray {
                            element,
                            qualification,
                            length: terminal_psi::ArrayExtent::Literal(length),
                        } => (element, qualification, length),
                        StorageShape::FixedArray { .. } => {
                            return Err(unavailable(
                                "array literal in a clause requires a fixed literal extent",
                            ));
                        }
                        _ => {
                            return Err(violation(
                                "array literal differs from its expected record result",
                            ));
                        }
                    };
                    let authored = table.expression_handles(*elements);
                    if authored.len() as u64 != length {
                        return Err(reject(
                            id,
                            origin,
                            format!(
                                "array literal has {} element(s) but expected {length}",
                                authored.len()
                            ),
                        ));
                    }
                    let element_type = crate::read::places::with_regions(
                        self.storage_value_type(id, element, qualification)?,
                        regions,
                    );
                    let mut terms = Vec::with_capacity(authored.len());
                    for &item in authored {
                        terms.push(self.clause_term(
                            id,
                            scope,
                            item,
                            ClauseUse::Value(Some(element_type)),
                        )?);
                    }
                    return Ok(ClauseTerm::Constructed(expected, terms));
                }
                ExpressionNode::ZeroValue(zero_type) => {
                    let ty = self.value_type(id, *zero_type)?;
                    if !self.agrees(Some(expected), Some(ty)) {
                        return Err(violation(
                            "called machine's body differs from its record result",
                        ));
                    }
                    return build_zero(self, ty, origin);
                }
                ExpressionNode::StructLiteral(literal) => literal,
                ExpressionNode::Integer(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Range(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::TypeExpression(_) => {
                    return Err(violation(
                        "called machine's body differs from its record result",
                    ));
                }
                _ => {
                    return Err(unavailable(
                        "called machine in a clause does not construct its returned record",
                    ));
                }
            };
            let (constructed, _) =
                self.record_literal_type(id, expression, literal, Some(expected))?;
            let exact_result = self.agrees(Some(expected), Some(constructed));
            let data = self.data_type(id, record)?;
            if !exact_result || (literal.case_symbol.is_some() && data.cases().is_empty()) {
                return Err(violation(
                    "record in a clause differs from its returned field schema",
                ));
            }
            if literal.case_symbol.is_some() || !data.cases().is_empty() || !data.erased.is_empty()
            {
                return Err(unavailable(
                    "record in a clause differs from its returned field schema",
                ));
            }
            let declared: Vec<ValueType> =
                data.fields().iter().map(|field| field.value_type).collect();
            let mut fields = (0..declared.len()).map(|_| None).collect::<Vec<_>>();
            for field in table.struct_fields(literal.fields) {
                let position = self
                    .source(id, record)?
                    .fields
                    .iter()
                    .position(|declared| *declared == field.field_symbol)
                    .ok_or_else(|| {
                        violation("record literal names a field outside its return type")
                    })?;
                let ty = declared[position];
                let term = self.clause_term(id, scope, field.value, ClauseUse::Value(Some(ty)))?;
                if fields[position].replace(term).is_some() {
                    return Err(violation("record literal repeats a returned field"));
                }
            }
            if literal.zero_omitted_fields {
                for (position, slot) in fields.iter_mut().enumerate() {
                    if slot.is_none() {
                        *slot = Some(build_zero(self, declared[position], origin)?);
                    }
                }
            }
            let fields = fields
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| violation("record in a clause has an unformed field"))?;
            return Ok(ClauseTerm::Constructed(expected, fields));
        }

        self.check_executable_domain_tests(id, scope, expression)?;

        // A mathematical integer: `embed` of a carrier value, an anonymous
        // integer, the address bound, or `+`, `-` and `*` of those.
        //
        // contracts.md, "Mathematical values and quantification": "Runtime
        // integer/address values enter mathematical integer arithmetic
        // through the total `embed` projection, retaining exact carrier
        // range." mathematical_values.md, "Integer terms": "These terms
        // denote unbounded mathematical integers and cannot overflow." So
        // nothing here computes in a carrier and no term owes a formation
        // condition.
        //
        // Refused by name: `/` and `%`, whose mathematical meaning is
        // rational division or a named quotient and remainder (contracts.md:
        // "Its result is always `Rat`"); shifts and bitwise operators; a
        // suffixed operator, since a mathematical integer has no carrier to
        // wrap or clamp at; a call other than `embed`, whose value is a
        // carrier value; a cast; and a runtime value or typed literal that is
        // not embedded, since no promotion of one into the mathematical
        // integers is implied.
        if matches!(usage, ClauseUse::Integer) {
            let read = match table.expression(expression) {
                ExpressionNode::Call(call)
                    if typed
                        .symbols
                        .builtin_function_for_symbol(call.target_symbol)
                        == Some(symbols::BuiltinFunction::IntegerEmbed) =>
                {
                    if call.runtime_call.is_some()
                        || call.requirement_application.is_valid()
                        || call.exact_coercion_target.is_valid()
                        || call.build_selection.is_valid()
                        || call.static_machine_parameter.is_valid()
                        || call.static_requirement_dispatch.is_some()
                        || call.quotient_operation.is_some()
                        || call.private_layout_operation.is_some()
                        || call.installed_interrupt_operation.is_some()
                        || call.layout_query.is_some()
                        || call.native_code_layout.is_some()
                    {
                        return Err(identity("integer embedding has an unformed application"));
                    }
                    if call.receiver.is_valid()
                        || call.operational_acknowledgement.acknowledges_suspend
                        || call.operational_acknowledgement.acknowledges_block
                        || !call.evidence_arguments.is_empty()
                    {
                        return Err(violation("integer embedding has an unformed application"));
                    }
                    self.applies_nothing(
                        id,
                        call.target_symbol,
                        call.authored_machine_application,
                        &call.machine_arguments,
                    )?;
                    let [argument] = table.expression_handles(call.arguments) else {
                        return Err(violation("embed of other than one value"));
                    };
                    // Embedding reads an integer's value without invoking a
                    // carrier operator. Domain qualifications do not change
                    // that value. The checker still proves the operand forms.
                    let (term, value_type) = self
                        .clause_term(id, scope, *argument, ClauseUse::Scalar(None))?
                        .scalar(id)?;
                    let ValueType::Scalar(ScalarType::Integer(carrier), _) = value_type else {
                        return Err(violation("embed of a value that is not an integer"));
                    };
                    if term.scalar_type() != ScalarType::Integer(carrier) {
                        return Err(identity(
                            "mathematical embedding changed its source carrier",
                        ));
                    }
                    IntegerMathTerm::embed(term)
                        .ok_or_else(|| identity("embed of a value that is not an integer"))?
                }
                ExpressionNode::Call(call) if self.integer_math_operation(call).is_some() => {
                    let operation = self
                        .integer_math_operation(call)
                        .expect("guard matched integer_math_operation");
                    if call.runtime_call.is_some()
                        || call.requirement_application.is_valid()
                        || call.exact_coercion_target.is_valid()
                        || call.build_selection.is_valid()
                        || call.static_machine_parameter.is_valid()
                        || call.static_requirement_dispatch.is_some()
                        || call.quotient_operation.is_some()
                        || call.private_layout_operation.is_some()
                        || call.installed_interrupt_operation.is_some()
                        || call.layout_query.is_some()
                        || call.native_code_layout.is_some()
                    {
                        return Err(identity(
                            "mathematical integer quotient or remainder has an unformed application",
                        ));
                    }
                    if call.receiver.is_valid()
                        || call.operational_acknowledgement.acknowledges_suspend
                        || call.operational_acknowledgement.acknowledges_block
                        || !call.evidence_arguments.is_empty()
                    {
                        return Err(violation(
                            "mathematical integer quotient or remainder has an unformed application",
                        ));
                    }
                    self.applies_nothing(
                        id,
                        call.target_symbol,
                        call.authored_machine_application,
                        &call.machine_arguments,
                    )?;
                    let [dividend, divisor] = table.expression_handles(call.arguments) else {
                        return Err(violation(
                            "mathematical integer quotient or remainder requires two arguments",
                        ));
                    };
                    let dividend = self
                        .clause_term(id, scope, *dividend, ClauseUse::Integer)?
                        .integer(id)?;
                    let divisor = self
                        .clause_term(id, scope, *divisor, ClauseUse::Integer)?
                        .integer(id)?;
                    match operation {
                        language_core::core_vocabulary::IntegerMathDeclaration::Quotient => {
                            IntegerMathTerm::Quotient(Box::new(dividend), Box::new(divisor))
                        }
                        language_core::core_vocabulary::IntegerMathDeclaration::Remainder => {
                            IntegerMathTerm::Remainder(Box::new(dividend), Box::new(divisor))
                        }
                    }
                }
                ExpressionNode::Call(_) => return Err(violation("call in a mathematical term")),
                // A proof integer has no runtime carrier. A literal with a
                // carrier suffix enters the proof only through `embed`.
                ExpressionNode::Integer(literal) => {
                    if literal.landing().is_some() {
                        return Err(violation(
                            "typed literal in a mathematical term without embed",
                        ));
                    }
                    let magnitude = literal.magnitude_u128().ok_or_else(|| {
                        unavailable("mathematical literal magnitude exceeds 128 bits")
                    })?;
                    IntegerMathLiteral::new(literal.is_negative() && magnitude != 0, magnitude)
                        .map(IntegerMathTerm::IntegerLiteral)
                        .map_err(|_| identity("invalid mathematical literal"))?
                }
                // numeric_values.md: wholly anonymous arithmetic is exact, and
                // contracts.md: "An anonymous integral final value can land
                // in mathematical `Int` or `Nat` without fractional-history
                // acknowledgment". So `(7 / 2) * 2` is the integer 7 here,
                // where a carrier landing would need an `as`.
                ExpressionNode::Binary(_) | ExpressionNode::Float(_)
                    if self.wholly_anonymous(expression) =>
                {
                    let (evaluated, operators) = self.anonymous_calculation(id, expression)?;
                    if !operators.is_empty() {
                        let owner = self.contract_operator_owner(id, scope)?;
                        self.complete_anonymous_operators(id, owner, &operators)?;
                    }
                    let value = evaluated.value.to_integer_exact().ok_or_else(|| {
                        violation("fractional anonymous value in a mathematical term")
                    })?;
                    let negative = value.is_negative();
                    let magnitude = value.abs().to_u128().ok_or_else(|| {
                        unavailable("mathematical literal magnitude exceeds 128 bits")
                    })?;
                    IntegerMathLiteral::new(negative && magnitude != 0, magnitude)
                        .map(IntegerMathTerm::IntegerLiteral)
                        .map_err(|_| identity("invalid mathematical literal"))?
                }
                ExpressionNode::Binary(binary) => {
                    // `embed(a +% b)` is the wrapped sum, embedded:
                    // "embedding a wrapped sum does not turn it into
                    // unbounded addition".
                    if !matches!(
                        crate::policy::suffix(binary.policy),
                        crate::policy::Suffix::Unwritten
                    ) {
                        return Err(violation("policy operator on mathematical integers"));
                    }
                    let operation: fn(
                        Box<IntegerMathTerm>,
                        Box<IntegerMathTerm>,
                    ) -> IntegerMathTerm = match binary.operator {
                        BinaryOperator::Add => IntegerMathTerm::Add,
                        BinaryOperator::Subtract => IntegerMathTerm::Subtract,
                        BinaryOperator::Multiply => IntegerMathTerm::Multiply,
                        BinaryOperator::Modulo => IntegerMathTerm::Remainder,
                        BinaryOperator::Divide => {
                            return Err(violation("mathematical division in a clause"));
                        }
                        _ => {
                            return Err(violation(
                                "mathematical operator other than add, subtract and multiply",
                            ));
                        }
                    };
                    let left = self
                        .clause_term(id, scope, binary.left, ClauseUse::Integer)?
                        .integer(id)?;
                    let right = self
                        .clause_term(id, scope, binary.right, ClauseUse::Integer)?
                        .integer(id)?;
                    operation(Box::new(left), Box::new(right))
                }
                ExpressionNode::Cast(_) => return Err(violation("cast in a mathematical term")),
                // counts_and_addresses.md: valid geometry proves
                // `embed(base) + embed(length) <= address::Bound` "in unbounded
                // proof integers". The bound is one past the largest
                // address. The scope says which address carrier: the
                // ordinary lowered one, or the exact retained model of a
                // bound callable.
                ExpressionNode::Name(_) | ExpressionNode::Member(_)
                    if self.address_bound(expression) =>
                {
                    let address =
                        crate::read::logical::MathematicalAddressContext::of(scope).carrier(id)?;
                    let bound = 1_u128
                        .checked_shl(u32::from(address.bits()))
                        .ok_or_else(|| {
                            unavailable("address bound outside mathematical literal support")
                        })?;
                    IntegerMathTerm::literal(semantic_vocabulary::IntegerValue::Unsigned(bound))
                }
                ExpressionNode::Name(_) | ExpressionNode::Member(_) => {
                    return Err(violation(
                        "runtime value in a mathematical term without embed",
                    ));
                }
                _ => {
                    return Err(violation(
                        "mathematical term other than embed, a literal and arithmetic",
                    ));
                }
            };
            self.complete_contract_operator(
                id,
                scope,
                expression,
                self.mathematical_operator_operands(),
            )?;
            return Ok(ClauseTerm::Integer(read));
        }

        // A carrier value. Keep the qualification with the value until its
        // consuming operation: a cast can remove a named domain; merely
        // naming the value cannot.
        if let ClauseUse::Scalar(expected) = usage {
            let landed_integer_term = |source_type: Option<semantic_vocabulary::IntegerType>,
                                       target_type: semantic_vocabulary::IntegerType,
                                       value: bignum::BigInt|
             -> Checked<(ScalarTerm, ValueType)> {
                let term = match source_type {
                    Some(source_type) => {
                        let formed = ScalarTerm::integer_literal(source_type, value)
                            .map_err(|_| identity("invalid landed integer term"))?;
                        ScalarTerm::IntegerExactCast {
                            source_type,
                            target_type,
                            operand: Box::new(formed),
                        }
                    }
                    None => ScalarTerm::integer_literal(target_type, value)
                        .map_err(|_| identity("invalid landed integer term"))?,
                };
                Ok((term, ValueType::plain(ScalarType::Integer(target_type))))
            };
            let mut operands = [None, None];
            // A clause such as `requires value < LIMIT` reads the value
            // `LIMIT`'s declaration stores, as the body's value reader does.
            let read = self.constant_value(id, expression)?;
            let (term, value_type) = 'read: {
                if let ExpressionNode::Member(member) = table.expression(read)
                    && let ExpressionNode::Name(name) = table.expression(member.receiver)
                    && let Some(position) = scope
                        .slots
                        .iter()
                        .position(|slot| slot.symbol == name.symbol)
                    && scope.slots[position].erased
                    && scope.slots[position].borrowed.is_some()
                    && let ValueType::Record(record, ..) = scope.slots[position].value_type
                {
                    let field = self
                        .source(id, record)?
                        .fields
                        .iter()
                        .position(|declared| *declared == member.selection.field_symbol())
                        .ok_or_else(|| violation("unknown erased referent field"))?;
                    let crate::StorageShape::Record(fields) = &self.data_type(id, record)?.shape
                    else {
                        return Err(identity("erased referent is not a record"));
                    };
                    let value_type = fields
                        .get(field)
                        .ok_or_else(|| identity("erased referent field"))?
                        .value_type;
                    let scalar_type = value_type
                        .scalar()
                        .ok_or_else(|| violation("erased referent field is not scalar"))?;
                    let value = scope
                        .values
                        .get(position)
                        .copied()
                        .flatten()
                        .and_then(|first| ValueId::new(first.get() + field as u64))
                        .ok_or_else(|| identity("erased referent field has no proof value"))?;
                    break 'read (
                        ScalarTerm::Value {
                            id: value,
                            scalar_type,
                        },
                        value_type,
                    );
                }
                if let ExpressionNode::Call(call) = table.expression(read)
                    && let Some((predicate, argument)) =
                        self.byte_observation_clause_call(id, call)?
                {
                    let (root, path, _) = self.byte_predicate_subject(id, scope, argument)?;
                    break 'read (
                        ScalarTerm::byte_sequence_predicate(predicate, root, path),
                        ValueType::plain(ScalarType::Boolean),
                    );
                }
                if let Some(logical) = &scope.logical
                    && let Some((value, scalar)) = logical.input(typed, read, false)?
                {
                    break 'read (
                        ScalarTerm::value(value, scalar),
                        ValueType::Scalar(scalar, Qualification::NONE),
                    );
                }
                // A Boolean static type propositions decide, such as a field
                // of the integer carrier query, is that Boolean
                // (`clause_truth`).
                if matches!(
                    table.expression(read),
                    ExpressionNode::Member(_)
                        | ExpressionNode::Call(_)
                        | ExpressionNode::Unary(_)
                        | ExpressionNode::Binary(_)
                ) {
                    let owner = self.contract_operator_owner(id, scope)?;
                    match self.read_static_truth(
                        id,
                        owner,
                        read,
                        crate::read::types::Reading::Clause,
                    )? {
                        Some(TypeTruth::Known(truth)) => {
                            break 'read (
                                ScalarTerm::Boolean(truth),
                                ValueType::plain(ScalarType::Boolean),
                            );
                        }
                        Some(TypeTruth::Open) => return Err(unavailable(OPEN_CARRIER_FAMILY)),
                        None => {}
                    }
                }
                {
                    let source = SourceOrigin::of(table.source_span(read));
                    if let Some(query) = self.resolve_carrier_query(id, read, source)? {
                        use crate::read::carriers::{
                            BoundsEndpoint, CarrierQuery, concrete_endpoint_bigint,
                        };
                        use semantic_vocabulary::{
                            IntegerSign, IntegerType, IntegerValue, IntegerWidth,
                        };
                        let u64_int = IntegerType::width_binder();
                        let u64_scalar = ScalarType::Integer(u64_int);
                        let (term, ty) = match query {
                            CarrierQuery::WidthBits(bits) => (
                                ScalarTerm::Integer {
                                    value: IntegerValue::Unsigned(u128::from(bits)),
                                    scalar_type: u64_int,
                                },
                                ValueType::plain(u64_scalar),
                            ),
                            CarrierQuery::WidthParam(param) => (
                                ScalarTerm::value(param.value, u64_scalar),
                                ValueType::plain(u64_scalar),
                            ),
                            CarrierQuery::Bounds { integer, endpoint } => {
                                let target_type = ValueType::plain(ScalarType::Integer(integer));
                                let term = match integer.width() {
                                    Some(IntegerWidth::Bits(_)) => {
                                        let small = match endpoint {
                                            BoundsEndpoint::Minimum => integer.minimum_value(),
                                            BoundsEndpoint::Maximum => integer.maximum_value(),
                                        };
                                        if let Some(value) = small {
                                            ScalarTerm::Integer {
                                                value,
                                                scalar_type: integer,
                                            }
                                        } else {
                                            let wide = concrete_endpoint_bigint(integer, endpoint)
                                                .ok_or_else(|| {
                                                    crate::reject(
                                                        id,
                                                        source,
                                                        "fixed-width integer exceeds compiler resource limit",
                                                    )
                                                })?;
                                            ScalarTerm::WideInteger {
                                                value: Box::new(wide),
                                                scalar_type: integer,
                                            }
                                        }
                                    }
                                    Some(IntegerWidth::Parameter(param)) => {
                                        let signed_min = |param: semantic_vocabulary::WidthParameter| -> Checked<ScalarTerm> {
                                            let i64_int = IntegerType::new(IntegerSign::Signed, 64)
                                                .expect("i64 is a fixed integer carrier");
                                            let neg_one = ScalarTerm::integer_exact_cast(
                                                i64_int,
                                                integer,
                                                ScalarTerm::Integer {
                                                    value: IntegerValue::Signed(-1),
                                                    scalar_type: i64_int,
                                                },
                                            )
                                            .map_err(|_| identity("signed minimum base cast failed"))?;
                                            let shift = ScalarTerm::exact_integer_subtract(
                                                u64_int,
                                                ScalarTerm::value(param.value, u64_scalar),
                                                ScalarTerm::Integer {
                                                    value: IntegerValue::Unsigned(1),
                                                    scalar_type: u64_int,
                                                },
                                            )
                                            .map_err(|_| identity("signed minimum shift count failed"))?;
                                            ScalarTerm::wrapping_integer_shift_left(
                                                integer, u64_int, neg_one, shift,
                                            )
                                            .map_err(|_| identity("signed minimum shift failed"))
                                        };
                                        match (integer.sign(), endpoint) {
                                            (IntegerSign::Unsigned, BoundsEndpoint::Minimum) => {
                                                ScalarTerm::integer_exact_cast(
                                                    u64_int,
                                                    integer,
                                                    ScalarTerm::Integer {
                                                        value: IntegerValue::Unsigned(0),
                                                        scalar_type: u64_int,
                                                    },
                                                )
                                                .map_err(|_| {
                                                    identity("unsigned minimum cast failed")
                                                })?
                                            }
                                            (IntegerSign::Unsigned, BoundsEndpoint::Maximum) => {
                                                let zero = ScalarTerm::integer_exact_cast(
                                                    u64_int,
                                                    integer,
                                                    ScalarTerm::Integer {
                                                        value: IntegerValue::Unsigned(0),
                                                        scalar_type: u64_int,
                                                    },
                                                )
                                                .map_err(|_| {
                                                    identity("unsigned maximum base cast failed")
                                                })?;
                                                ScalarTerm::integer_bitwise_not(integer, zero)
                                                    .map_err(|_| {
                                                        identity(
                                                            "unsigned maximum bitwise not failed",
                                                        )
                                                    })?
                                            }
                                            (IntegerSign::Signed, BoundsEndpoint::Minimum) => {
                                                signed_min(param)?
                                            }
                                            (IntegerSign::Signed, BoundsEndpoint::Maximum) => {
                                                let min_term = signed_min(param)?;
                                                ScalarTerm::integer_bitwise_not(integer, min_term)
                                                    .map_err(|_| {
                                                    identity("signed maximum bitwise not failed")
                                                })?
                                            }
                                        }
                                    }
                                    None => {
                                        return Err(crate::reject(
                                            id,
                                            source,
                                            "integer bounds query requires an unqualified fixed-width integer type",
                                        ));
                                    }
                                };
                                (term, target_type)
                            }
                        };
                        break 'read (term, ty);
                    }
                }
                match table.expression(read) {
                    ExpressionNode::Name(path) if path.static_application.is_valid() => {
                        return Err(unavailable("applied name used as a plain scalar term"));
                    }
                    ExpressionNode::Name(path)
                        if self
                            .typed
                            .named_const_declaration(path)
                            .is_some_and(|constant| {
                                constant.pending_target_observation
                                    && constant.evaluated_value.is_none()
                            }) =>
                    {
                        let constant = self
                            .typed
                            .named_const_declaration(path)
                            .expect("checked deferred constant");
                        let (application, scalar_type) =
                            self.deferred_scalar_constant(id, constant)?;
                        (
                            ScalarTerm::Application {
                                application,
                                scalar_type,
                            },
                            ValueType::plain(scalar_type),
                        )
                    }
                    // The reserved result, by the owner identity stage 02
                    // recorded, never by its spelling. calls_and_outcomes.md:
                    // "The reserved result occurrence belongs to its contract
                    // owner, not any local or parameter spelled `result`."
                    ExpressionNode::Name(path) if path.reserved_result_of.is_valid() => {
                        self.require_result_owner(id, scope, path.reserved_result_of)?;
                        match scope.result {
                            ResultTerm::Named(value, scalar_type, qualification) => (
                                ScalarTerm::Value {
                                    id: value,
                                    scalar_type,
                                },
                                ValueType::Scalar(scalar_type, qualification),
                            ),
                            ResultTerm::Structural(root, ty) => {
                                return Ok(ClauseTerm::Place(
                                    semantic_vocabulary::StructuralCaseSubject::new(
                                        root,
                                        Vec::new(),
                                    ),
                                    ty,
                                ));
                            }
                            ResultTerm::Absent(why) => return Err(violation(why)),
                            ResultTerm::Unsupported(why) => return Err(unavailable(why)),
                        }
                    }
                    // A value parameter bound to its argument, including one
                    // of an applied data declaration whose `requires` also
                    // names its fields.
                    ExpressionNode::Name(path)
                        if path.symbol.is_valid()
                            && scope.bound.iter().any(|(symbol, _)| *symbol == path.symbol) =>
                    {
                        if table.name_path_members(path.members).len() != 1 {
                            return Err(violation("projected value parameter"));
                        }
                        let (position, literal) = scope
                            .bound
                            .iter()
                            .enumerate()
                            .find(|(_, (symbol, _))| *symbol == path.symbol)
                            .map(|(position, (_, literal))| (position, literal.clone()))
                            .ok_or_else(|| identity("value parameter binding"))?;
                        let qualification = if let Some(domain) =
                            self.typed.domain_definition(scope.owner)
                            && domain.subject_symbol == path.symbol
                            && domain.target_type.is_valid()
                        {
                            self.value_type(id, domain.target_type)?.qualification()
                        } else {
                            self.use_unfolded_argument(id, scope.owner, position)?
                        };
                        let scalar_type = literal.scalar_type();
                        (literal, ValueType::Scalar(scalar_type, qualification))
                    }
                    ExpressionNode::Member(member)
                        if matches!(
                            member.selection,
                            crate::source_state::expression::MemberSelection::CollectionMeasure(
                                crate::source_state::expression::CollectionMeasure::Length
                            )
                        ) =>
                    {
                        if !scope.formal_fields
                            && scope.subject.is_none()
                            && !matches!(scope.result, ResultTerm::Structural(..))
                        {
                            return Err(unavailable("extent without a structural subject"));
                        }
                        let Some((root, read_path, receiver)) =
                            self.read_projection(id, scope, member.receiver, None)?
                        else {
                            return Err(unavailable("extent without an exact formal descriptor"));
                        };
                        // A descriptor beneath a runtime index, such as
                        // `partitions[selected].records.length`, has no
                        // static path. Its length is the same indexed
                        // observation a scalar element read makes, ending
                        // at the descriptor's extent.
                        let Some(path) = static_read_path(&read_path) else {
                            let Some(record) = self
                                .opened(id, Some(receiver), Access::Read)?
                                .map(crate::read::authority::Opened::record)
                            else {
                                return Err(violation("extent of non-collection storage"));
                            };
                            let shape = &self.data_type(id, record)?.shape;
                            if shape.fixed_array_extent().is_some() {
                                return Err(unavailable(
                                    "indexed extent of storage without a stored length",
                                ));
                            }
                            if shape.length_operation().is_none() {
                                return Err(violation("extent without its descriptor operation"));
                            }
                            let scalar_type = ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned,
                                    64,
                                )
                                .expect("u64 is valid"),
                            );
                            let mut path = read_path;
                            path.push(semantic_vocabulary::ScalarReadProjection::Extent);
                            break 'read (
                                ScalarTerm::StructuralRead {
                                    root,
                                    path,
                                    scalar_type,
                                },
                                ValueType::plain(scalar_type),
                            );
                        };
                        let Some(record) = self
                            .opened(id, Some(receiver), Access::Read)?
                            .map(crate::read::authority::Opened::record)
                        else {
                            return Err(violation("extent of non-collection storage"));
                        };
                        let scalar_type = semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .expect("u64 is valid");
                        let shape = &self.data_type(id, record)?.shape;
                        let length = if let Some(length) = shape.fixed_array_extent() {
                            // Taking a type's constant length must not erase
                            // the obligation to establish a payload before
                            // selecting it.
                            if path.iter().any(|segment| {
                                matches!(segment, CanonicalStructuralPathSegment::Case(_))
                            }) {
                                return Err(unavailable(
                                    "fixed array length through an unestablished case payload",
                                ));
                            }
                            match length {
                                terminal_psi::ArrayExtent::Literal(length) => ScalarTerm::Integer {
                                    scalar_type,
                                    value: semantic_vocabulary::IntegerValue::Unsigned(
                                        length.into(),
                                    ),
                                },
                                terminal_psi::ArrayExtent::Parameter { owner, value } => {
                                    let binding = self.extent_input(id, owner, value)?;
                                    let ScalarType::Integer(input_type) = binding.scalar_type
                                    else {
                                        return Err(identity(
                                            "fixed-array length input is not an integer",
                                        ));
                                    };
                                    let term = ScalarTerm::Value {
                                        id: value,
                                        scalar_type: binding.scalar_type,
                                    };
                                    if input_type == scalar_type {
                                        term
                                    } else {
                                        ScalarTerm::integer_widen(input_type, scalar_type, term)
                                            .map_err(|_| {
                                                unavailable(
                                                    "fixed-array length has no count conversion",
                                                )
                                            })?
                                    }
                                }
                                terminal_psi::ArrayExtent::Application(application) => {
                                    let input_scalar = self
                                        .scalar_applications
                                        .scalar_type(application)
                                        .ok_or_else(|| {
                                            identity(
                                                "fixed-array length has no declared scalar application",
                                            )
                                        })?;
                                    let ScalarType::Integer(input_type) = input_scalar else {
                                        return Err(identity(
                                            "fixed-array length application is not an integer",
                                        ));
                                    };
                                    let term = ScalarTerm::Application {
                                        application,
                                        scalar_type: input_scalar,
                                    };
                                    if input_type == scalar_type {
                                        term
                                    } else {
                                        ScalarTerm::integer_widen(input_type, scalar_type, term)
                                            .map_err(|_| {
                                                unavailable(
                                                    "fixed-array length has no count conversion",
                                                )
                                            })?
                                    }
                                }
                            }
                        } else if shape.length_operation().is_some() {
                            ScalarTerm::ViewExtent {
                                root,
                                path,
                                scalar_type,
                            }
                        } else {
                            return Err(violation("extent without its descriptor operation"));
                        };
                        (length, ValueType::plain(ScalarType::Integer(scalar_type)))
                    }
                    // A field of storage the clause names: `self.value` or a
                    // field named bare in a data clause, `p.first` of a
                    // record formal where the clause reads inputs, and a
                    // field of a structural `result`. Its term is the root
                    // and the dense field and case identities down to it.
                    // `$held.slot` continues across the stored reference's
                    // `Referent` crossing to the scalar it refers to.
                    node @ (ExpressionNode::Name(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Indexed(_)
                    | ExpressionNode::Unary(_))
                        if crate::read::contracts::stored_referent_read(table, node)
                            && (scope.subject.is_some()
                                || (!matches!(node, ExpressionNode::Name(_))
                                    && (scope.formal_fields
                                        || matches!(
                                            scope.result,
                                            ResultTerm::Structural(..)
                                        ))))
                            && let Some((root, path, value_type)) =
                                self.read_projection(id, scope, read, None)? =>
                    {
                        let Some(path) = static_read_path(&path) else {
                            let ValueType::Scalar(scalar_type, _) = value_type else {
                                return Err(unavailable(
                                    "indexed observation does not select a scalar",
                                ));
                            };
                            if matches!(scalar_type, ScalarType::Callable(_)) {
                                return Err(unavailable("callable field in a clause"));
                            }
                            break 'read (
                                ScalarTerm::StructuralRead {
                                    root,
                                    path,
                                    scalar_type,
                                },
                                value_type,
                            );
                        };
                        let term = match value_type {
                            ValueType::Rigid(_) => {
                                return Err(unavailable("field of a rigid type in a clause"));
                            }
                            ValueType::Scalar(ScalarType::Integer(scalar_type), _) => {
                                ScalarTerm::IntegerField {
                                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                                    root,
                                    path,
                                    scalar_type,
                                }
                            }
                            ValueType::Scalar(ScalarType::Boolean, _) => ScalarTerm::BooleanField {
                                version: semantic_vocabulary::ContentPlaceVersion::Current,
                                root,
                                path,
                            },
                            ValueType::Scalar(ScalarType::IeeeFloat(format), _) => {
                                ScalarTerm::ieee_float_field_path(root, path, format)
                            }
                            ValueType::Scalar(ScalarType::Callable(_), _) => {
                                return Err(unavailable("callable field in a clause"));
                            }
                            ValueType::Record(_, _, _) => {
                                return Ok(ClauseTerm::Place(
                                    semantic_vocabulary::StructuralCaseSubject::new(root, path),
                                    value_type,
                                ));
                            }
                        };
                        (term, value_type)
                    }
                    // `$value` reads the scalar a borrowed formal refers to.
                    // That referent is storage, so the clause's consumer
                    // observes it at entry or completion through the same
                    // exact input place as a projected record field.
                    // `$(@value as @u32)` reads a float value through a
                    // same-width shared view of its unsigned bits
                    // (recasts.md): the bits the value presents. This is
                    // the body of `|float|::to_bits`, so a clause that
                    // calls it names those bits.
                    ExpressionNode::Unary(unary)
                        if unary.operator == UnaryOperator::Dereference
                            && let ExpressionNode::Cast(cast) = table.expression(unary.operand)
                            && let Some(borrow) = table.borrow_expression(cast.value)
                            && borrow.access == language_core::ReferenceAccess::Shared =>
                    {
                        // A recast keeps the borrow's access and records the
                        // referent it presents as its target type.
                        let referee = match *typed
                            .type_reference_table
                            .type_reference(cast.target_type)
                        {
                            crate::source_state::types::TypeReferenceNode::Reference {
                                referee,
                                access: language_core::ReferenceAccess::Shared,
                                ..
                            } => referee,
                            crate::source_state::types::TypeReferenceNode::Reference { .. } => {
                                return Err(violation(
                                    "a clause reads a representation view other than a shared one",
                                ));
                            }
                            _ => cast.target_type,
                        };
                        let target = self.value_type(id, referee)?;
                        let (operand, source) = self
                            .clause_term(id, scope, borrow.target, ClauseUse::Scalar(None))?
                            .scalar(id)?;
                        let (
                            ValueType::Scalar(ScalarType::IeeeFloat(format), Qualification::NONE),
                            ValueType::Scalar(ScalarType::Integer(integer), Qualification::NONE),
                        ) = (source, target)
                        else {
                            return Err(unavailable(
                                "a clause reads a representation view other than a float's unsigned bits",
                            ));
                        };
                        if integer != format.bits_type() {
                            return Err(unavailable(
                                "a clause reads a representation view other than a float's unsigned bits",
                            ));
                        }
                        let term = ScalarTerm::ieee_float_bits(format, operand)
                            .map_err(|_| identity("a float bits view reads another format"))?;
                        (term, target)
                    }
                    ExpressionNode::Unary(unary)
                        if unary.operator == UnaryOperator::Dereference =>
                    {
                        let ExpressionNode::Name(path) = table.expression(unary.operand) else {
                            return Err(unavailable(
                                "dereference of other than a borrowed formal in a clause",
                            ));
                        };
                        if path.reserved_result_of.is_valid() || path.static_application.is_valid()
                        {
                            return Err(unavailable(
                                "dereference of other than a borrowed formal in a clause",
                            ));
                        }
                        let slot = self.slot_of(id, scope.slots, path)?;
                        if scope.slots[slot].borrowed.is_none() {
                            return Err(violation(
                                "dereference of other than a borrowed formal in a clause",
                            ));
                        }
                        if !scope.formal_fields {
                            return Err(unavailable(
                                "borrowed formal outside an admitted storage clause",
                            ));
                        }
                        let ValueType::Scalar(scalar_type, qualification) =
                            scope.slots[slot].value_type
                        else {
                            return Err(unavailable("record formal named whole in a clause"));
                        };
                        if scope.slots[slot].erased {
                            let id =
                                scope.values.get(slot).copied().flatten().ok_or_else(|| {
                                    identity("erased referent has no proof value")
                                })?;
                            break 'read (
                                ScalarTerm::Value { id, scalar_type },
                                ValueType::Scalar(scalar_type, qualification),
                            );
                        }
                        let root = formal_place(id, scope.slots, slot)?;
                        let version = semantic_vocabulary::ContentPlaceVersion::Current;
                        let term = match scalar_type {
                            ScalarType::Integer(integer) => ScalarTerm::IntegerField {
                                version,
                                root,
                                path: Vec::new(),
                                scalar_type: integer,
                            },
                            ScalarType::Boolean => ScalarTerm::BooleanField {
                                version,
                                root,
                                path: Vec::new(),
                            },
                            ScalarType::IeeeFloat(format) => {
                                ScalarTerm::ieee_float_field_path(root, Vec::new(), format)
                            }
                            ScalarType::Callable(_) => {
                                return Err(unavailable("callable field in a clause"));
                            }
                        };
                        (term, ValueType::Scalar(scalar_type, qualification))
                    }
                    ExpressionNode::Name(path) => {
                        let slot = self.slot_of(id, scope.slots, path)?;
                        if matches!(scope.slots[slot].value_type, ValueType::Record(..))
                            && let Some((root, path, ty)) = self.projected(id, scope, read)?
                        {
                            return Ok(ClauseTerm::Place(
                                semantic_vocabulary::StructuralCaseSubject::new(root, path),
                                ty,
                            ));
                        }
                        // A borrowed scalar named bare is the reference, not
                        // the value it refers to. expressions.md, "Explicit
                        // dereference": "Omega never inserts a dereference to
                        // satisfy an expected value type", operator operands
                        // included, so a clause reads it as a body does.
                        if scope.slots[slot].borrowed.is_some() {
                            let ValueType::Scalar(referent, _) = scope.slots[slot].value_type
                            else {
                                return Err(unavailable("record formal named whole in a clause"));
                            };
                            return Err(crate::read::rejections::implicit_dereference(
                                id,
                                SourceOrigin::of(table.source_span(read)),
                                referent,
                            ));
                        }
                        // A record formal is a place, not a scalar value: a
                        // clause names it through the field projection above.
                        // A policy-qualified formal is named as its stored
                        // value: a comparison of it compares that value
                        // whatever the policy.
                        let ValueType::Scalar(scalar_type, qualification) =
                            scope.slots[slot].value_type
                        else {
                            return Err(unavailable("record formal named whole in a clause"));
                        };
                        if matches!(scalar_type, ScalarType::Callable(_)) {
                            return Err(unavailable("callable value in a clause"));
                        }
                        // Contracts name the supplied scalar value in every
                        // clause. Lowering initializes the body's working
                        // slot from this formal ValueId; assignments and
                        // writable loans can change that slot without
                        // rebinding the logical input. Returns and calls
                        // substitute these same immutable identities, so no
                        // runtime snapshot or additional custody is needed.
                        let value = scope
                            .values
                            .get(slot)
                            .copied()
                            .flatten()
                            .ok_or_else(|| identity("formal identity"))?;
                        (
                            ScalarTerm::Value {
                                id: value,
                                scalar_type,
                            },
                            ValueType::Scalar(scalar_type, qualification),
                        )
                    }
                    // Other formal projections need their own input or
                    // completion storage correspondence; a readable spelling
                    // does not supply it.
                    ExpressionNode::Member(_) => {
                        break 'read self
                            .clause_term(id, scope, read, ClauseUse::Value(None))?
                            .scalar(id)?;
                    }
                    // Index of a non-storage array value: untyped array literals
                    // (including nested literals and const array specializations)
                    // select their element directly while retaining sibling
                    // formation; typed constructed arrays (helper calls, record
                    // fields, typed literals, and `zero_value`) unpack through
                    // `ClauseUse::Value`.
                    ExpressionNode::Indexed(_) => {
                        if let Some(element) =
                            self.unpack_untyped_array_index(id, scope, read, expected)?
                        {
                            break 'read self
                                .clause_term(id, scope, element, ClauseUse::Scalar(expected))?
                                .scalar(id)?;
                        }
                        break 'read self
                            .clause_term(id, scope, read, ClauseUse::Value(None))?
                            .scalar(id)?;
                    }
                    ExpressionNode::ZeroValue(zero_type) => {
                        let ty = self.value_type(id, *zero_type)?;
                        break 'read build_zero(
                            self,
                            ty,
                            SourceOrigin::of(table.source_span(read)),
                        )?
                        .scalar(id)?;
                    }
                    ExpressionNode::Integer(literal)
                        if literal.landing().is_none()
                            && matches!(expected, Some(ScalarType::IeeeFloat(_))) =>
                    {
                        let Some(ScalarType::IeeeFloat(format)) = expected else {
                            unreachable!("float landing selected this arm")
                        };
                        let (value, _) = self.anonymous_float(id, read, format)?;
                        (
                            ScalarTerm::IeeeFloatLiteral(value),
                            ValueType::plain(ScalarType::IeeeFloat(format)),
                        )
                    }
                    // Decimal literals are exact rationals (`numeric_values.md`):
                    // `1.0e0` lands in an integer type as `1`, while `1.5` is
                    // refused as fractional.
                    ExpressionNode::Float(literal)
                        if literal.landing().is_none()
                            && matches!(expected, Some(ScalarType::Integer(_))) =>
                    {
                        let (source_type, target_type, value, _) = self.land_anonymous_integer(
                            id,
                            read,
                            expected,
                            crate::read::types::AnonymousLanding::Implicit,
                        )?;
                        landed_integer_term(source_type, target_type, value)?
                    }
                    ExpressionNode::Float(literal) => {
                        let value = self.float_literal(
                            id,
                            literal,
                            expected,
                            SourceOrigin::of(table.source_span(read)),
                        )?;
                        (
                            ScalarTerm::IeeeFloatLiteral(value),
                            ValueType::plain(ScalarType::IeeeFloat(value.format())),
                        )
                    }
                    ExpressionNode::Integer(literal) => {
                        Self::require_exact_integer_literal(id, literal)?;
                        let literal_source = SourceOrigin::of(table.source_span(read));
                        let integer =
                            self.literal_carrier(id, literal, expected, literal_source)?;
                        let value = literal
                            .value_bignum()
                            .ok_or_else(|| identity("invalid integer literal"))?;
                        if matches!(
                            integer.width(),
                            Some(semantic_vocabulary::IntegerWidth::Parameter(_))
                        ) {
                            let source_type = self.land_parametric_integer(
                                id,
                                &value,
                                integer,
                                literal_source,
                                "this integer literal has value",
                            )?;
                            landed_integer_term(Some(source_type), integer, value)?
                        } else {
                            let term = ScalarTerm::integer_literal(integer, value.clone())
                                .map_err(|_| {
                                    reject(
                                        id,
                                        literal_source,
                                        format!(
                                            "this integer literal has value {value}, which does \
                                             not fit in `{}`",
                                            crate::read::rejections::scalar_named(
                                                ScalarType::Integer(integer)
                                            ),
                                        ),
                                    )
                                })?;
                            (term, ValueType::plain(ScalarType::Integer(integer)))
                        }
                    }
                    ExpressionNode::Binary(_)
                        if self.wholly_anonymous(read)
                            && matches!(expected, Some(ScalarType::IeeeFloat(_))) =>
                    {
                        let Some(ScalarType::IeeeFloat(format)) = expected else {
                            unreachable!("float landing selected this arm")
                        };
                        let (value, operators) = self.anonymous_float(id, read, format)?;
                        if !operators.is_empty() {
                            let owner = self.contract_operator_owner(id, scope)?;
                            self.complete_anonymous_operators(id, owner, &operators)?;
                        }
                        (
                            ScalarTerm::IeeeFloatLiteral(value),
                            ValueType::plain(ScalarType::IeeeFloat(format)),
                        )
                    }
                    ExpressionNode::Binary(_) if self.wholly_anonymous(read) => {
                        let (source_type, target_type, value, operators) = self
                            .land_anonymous_integer(
                                id,
                                read,
                                expected,
                                crate::read::types::AnonymousLanding::Implicit,
                            )?;
                        if !operators.is_empty() {
                            let owner = self.contract_operator_owner(id, scope)?;
                            self.complete_anonymous_operators(id, owner, &operators)?;
                        }
                        landed_integer_term(source_type, target_type, value)?
                    }
                    ExpressionNode::Boolean(value) => (
                        ScalarTerm::Boolean(*value),
                        ValueType::plain(ScalarType::Boolean),
                    ),
                    // `left <op><suffix> right`: the value the operator
                    // computes under its policy. The operator means here
                    // what it means in a body (`crate::policy`):
                    // both operands are unqualified integers of one carrier,
                    // an anonymous operand lands in its partner's carrier, a
                    // shift's count keeps its own type, and the result is
                    // the bare carrier. contracts.md, "Total arithmetic":
                    // "Wrapping and Saturating discharge primitive
                    // definedness not resolved by their overflow policy, such
                    // as a nonzero divisor." A divide or remainder therefore
                    // owes a condition before it forms a term. Declaration
                    // formation checks that condition before using the
                    // clause.
                    // A case test is a proposition, not a carrier value: it
                    // is an operand only of `==` or `!=` in a whole clause
                    // (`read_clause`), never of arithmetic or a call.
                    ExpressionNode::Binary(binary)
                        if binary.operator == BinaryOperator::CaseMembership =>
                    {
                        return Err(unavailable(
                            "case test as a value outside a Boolean comparison",
                        ));
                    }
                    ExpressionNode::Binary(binary) => {
                        let source_left = SourceOrigin::of(table.source_span(binary.left));
                        // A comparison computes a Boolean from operands of
                        // their own type, so what the position expects of
                        // the result says nothing of them.
                        let comparison = matches!(
                            binary.operator,
                            BinaryOperator::Equal
                                | BinaryOperator::NotEqual
                                | BinaryOperator::Less
                                | BinaryOperator::LessOrEqual
                                | BinaryOperator::Greater
                                | BinaryOperator::GreaterOrEqual
                        );
                        let expected = if comparison { None } else { expected };
                        let suffix = match crate::policy::suffix(binary.policy) {
                            crate::policy::Suffix::Unwritten => None,
                            // "An arithmetic operation whose selected meaning
                            // can transfer control cannot form a proof term.
                            // It is not silently read as Exact or
                            // mathematical arithmetic."
                            crate::policy::Suffix::Trapping => {
                                return Err(reject(
                                    id,
                                    SourceOrigin::of(table.source_span(read)),
                                    "a trapping operator (`+!`, `-!`, `*!`) in a contract clause: \
                                     an operation that can crash forms no proof term, and it is \
                                     not read as exact or mathematical arithmetic",
                                ));
                            }
                            crate::policy::Suffix::Total(policy) => Some(policy),
                        };
                        let anonymous = (
                            self.wholly_anonymous(binary.left),
                            self.wholly_anonymous(binary.right),
                        );
                        if suffix.is_some() && anonymous == (true, true) {
                            return Err(reject(id, source_left, crate::policy::WHOLLY_ANONYMOUS));
                        }
                        let ((left, left_type), (right, right_type)) = if anonymous.0 {
                            let right = self
                                .clause_term(id, scope, binary.right, ClauseUse::Scalar(expected))?
                                .scalar(id)?;
                            let left = self
                                .clause_term(
                                    id,
                                    scope,
                                    binary.left,
                                    ClauseUse::Scalar(right.1.scalar()),
                                )?
                                .scalar(id)?;
                            (left, right)
                        } else {
                            let left = self
                                .clause_term(id, scope, binary.left, ClauseUse::Scalar(expected))?
                                .scalar(id)?;
                            let right = self
                                .clause_term(
                                    id,
                                    scope,
                                    binary.right,
                                    ClauseUse::Scalar(left.1.scalar()),
                                )?
                                .scalar(id)?;
                            (left, right)
                        };
                        let (operation, policy, selected) =
                            crate::read::expressions::binary_selection(
                                id,
                                binary.operator,
                                Some(left_type),
                                Some(right_type),
                                anonymous,
                                suffix,
                                (
                                    source_left,
                                    SourceOrigin::of(table.source_span(binary.right)),
                                ),
                            )?;
                        let operation = operation.ok_or_else(|| {
                            unavailable("short-circuit expression is not a scalar arithmetic term")
                        })?;
                        // `a < b` is the Boolean value it computes wherever a
                        // clause writes one, as an operand (`flag == (a < b)`)
                        // as well as a whole clause. `>` and `>=` are the
                        // same relations with the operands exchanged, and
                        // `!=` is the negation of `==`.
                        let term = if comparison {
                            if suffix.is_some() || policy.is_some() {
                                return Err(identity(
                                    "comparison under an arithmetic policy as a Boolean value",
                                ));
                            }
                            let unrelated = |_| {
                                identity(
                                    "comparison as a Boolean value of operands it does not relate",
                                )
                            };
                            match (left_type.scalar(), right_type.scalar()) {
                                (Some(ScalarType::Boolean), Some(ScalarType::Boolean)) => {
                                    let equal = ScalarTerm::boolean_equal(left, right)
                                        .map_err(unrelated)?;
                                    match binary.operator {
                                        BinaryOperator::Equal => equal,
                                        BinaryOperator::NotEqual => {
                                            ScalarTerm::boolean_not(equal).map_err(unrelated)?
                                        }
                                        _ => {
                                            return Err(identity("order of two Boolean values"));
                                        }
                                    }
                                }
                                (
                                    Some(ScalarType::Integer(carrier)),
                                    Some(ScalarType::Integer(other)),
                                ) => {
                                    let (carrier, left, right) = if matches!(
                                        binary.operator,
                                        BinaryOperator::Greater | BinaryOperator::GreaterOrEqual
                                    ) {
                                        (other, right, left)
                                    } else {
                                        (carrier, left, right)
                                    };
                                    match binary.operator {
                                        BinaryOperator::Equal => {
                                            ScalarTerm::integer_equal(carrier, left, right)
                                                .map_err(unrelated)?
                                        }
                                        BinaryOperator::NotEqual => ScalarTerm::boolean_not(
                                            ScalarTerm::integer_equal(carrier, left, right)
                                                .map_err(unrelated)?,
                                        )
                                        .map_err(unrelated)?,
                                        BinaryOperator::Less | BinaryOperator::Greater => {
                                            ScalarTerm::integer_less_than(carrier, left, right)
                                                .map_err(unrelated)?
                                        }
                                        _ => {
                                            ScalarTerm::integer_less_or_equal(carrier, left, right)
                                                .map_err(unrelated)?
                                        }
                                    }
                                }
                                _ => {
                                    return Err(identity(
                                        "comparison as a Boolean value of operands that are neither integers nor bool",
                                    ));
                                }
                            }
                        } else {
                            let Some(ScalarType::Integer(carrier)) = selected.scalar() else {
                                return Err(identity(
                                    "arithmetic contract term has no selected integer carrier",
                                ));
                            };
                            if policy == Some(crate::body::Policy::Trapping) {
                                return Err(reject(
                                    id,
                                    SourceOrigin::of(table.source_span(read)),
                                    "a trapping arithmetic operation in a contract clause: \
                                     an operation that can crash forms no proof term, and it is \
                                     not read as exact or mathematical arithmetic",
                                ));
                            }
                            crate::policy::term(operation, policy, carrier, left, right)
                                .ok_or_else(|| {
                                unavailable(
                                    "selected arithmetic operator has no canonical contract term",
                                )
                            })?
                        };
                        // Source selection must see the operands this reader
                        // actually checked; unknown operands would leave
                        // unrelated overloads eligible.
                        operands = [left_type, right_type]
                            .map(|value| self.operator_operand_reference(value));
                        (term, selected)
                    }
                    // `!b` is a Boolean value wherever a clause writes one,
                    // as an operand (`a == !b`) as well as a whole clause.
                    ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                        let (operand, value_type) = self
                            .clause_term(
                                id,
                                scope,
                                unary.operand,
                                ClauseUse::Scalar(Some(ScalarType::Boolean)),
                            )?
                            .scalar(id)?;
                        if value_type != ValueType::plain(ScalarType::Boolean) {
                            return Err(violation("logical negation of a value that is not bool"));
                        }
                        let term = ScalarTerm::boolean_not(operand).map_err(|_| {
                            identity("logical negation of a value that is not bool")
                        })?;
                        (term, value_type)
                    }
                    ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::BitwiseNot => {
                        let (operand, value_type) = self
                            .clause_term(id, scope, unary.operand, ClauseUse::Scalar(expected))?
                            .scalar(id)?;
                        let Some(result @ ValueType::Scalar(ScalarType::Integer(carrier), _)) =
                            crate::policy::bitwise_not_type(value_type)
                        else {
                            return Err(violation(
                                "bitwise complement on an operand without a core word signature",
                            ));
                        };
                        let term = ScalarTerm::integer_bitwise_not(carrier, operand)
                            .map_err(|_| identity("bitwise complement term"))?;
                        (term, result)
                    }
                    ExpressionNode::Cast(cast)
                        if cast.form == language_core::cast_form::CastForm::Value
                            && cast.result_type.is_valid() =>
                    {
                        let after = self.qualified_scalar_type(id, cast.result_type)?;
                        let landing = after.scalar().filter(|_| self.wholly_anonymous(cast.value));
                        let (term, before) = match landing {
                            // `as` lands the complete anonymous operand here
                            // as in a body (`Program::cast`), fractional
                            // intermediates included.
                            Some(integer @ ScalarType::Integer(_))
                                if !matches!(
                                    table.expression(cast.value),
                                    ExpressionNode::Integer(_)
                                ) =>
                            {
                                let (source_type, target_type, value, operators) = self
                                    .land_anonymous_integer(
                                        id,
                                        cast.value,
                                        Some(integer),
                                        crate::read::types::AnonymousLanding::ExplicitAs,
                                    )?;
                                if !operators.is_empty() {
                                    let owner = self.contract_operator_owner(id, scope)?;
                                    self.complete_anonymous_operators(id, owner, &operators)?;
                                }
                                landed_integer_term(source_type, target_type, value)?
                            }
                            _ => self
                                .clause_term(id, scope, cast.value, ClauseUse::Scalar(landing))?
                                .scalar(id)?,
                        };
                        if before == after {
                            break 'read (term, after);
                        }
                        if let (
                            ValueType::Scalar(ScalarType::Integer(from), Qualification::NONE),
                            ValueType::Scalar(ScalarType::Integer(to), Qualification::NONE),
                        ) = (before, after)
                            && !from.is_address()
                            && !to.is_address()
                        {
                            // Widening is total. A narrowing or sign change
                            // must form its representability obligation
                            // before this clause can be used.
                            let converted = if from.can_widen_to(to) {
                                ScalarTerm::integer_widen(from, to, term)
                            } else {
                                ScalarTerm::integer_exact_cast(from, to, term)
                            };
                            break 'read (
                                converted.map_err(|_| {
                                    identity("integer cast with no exact carrier conversion")
                                })?,
                                after,
                            );
                        }
                        self.scalar_domain_cast_type(
                            id,
                            cast.result_type,
                            before,
                            SourceOrigin::of(table.source_span(read)),
                        )?;
                        return Err(violation(
                            "value cast in a clause changes its qualification",
                        ));
                    }
                    ExpressionNode::Cast(cast) => {
                        let entry = match cast.form {
                            language_core::cast_form::CastForm::Value => {
                                return Err(identity(
                                    "value cast in a clause lost its result type",
                                ));
                            }
                            language_core::cast_form::CastForm::Recast(_) => {
                                return Err(reject(
                                    id,
                                    SourceOrigin::of(table.source_span(read)),
                                    "reference recast cannot be used as a scalar value in a clause",
                                ));
                            }
                            language_core::cast_form::CastForm::Entry(entry) => entry,
                        };
                        let run = self.read_domain_cast(
                            id,
                            crate::read::casts::CastContext::Clause,
                            expression,
                            cast,
                            entry,
                        )?;
                        let (term, actual) = self
                            .clause_term(id, scope, run.value, ClauseUse::Scalar(expected))?
                            .scalar(id)?;
                        if actual != run.input {
                            return Err(violation(
                                "domain cast does not account for the clause operand's qualifications",
                            ));
                        }
                        for (domain, source) in run.removed {
                            self.domain_removal(id, domain, actual, source)?;
                        }
                        // All entries refer to this one immutable scalar term.
                        (term, run.result)
                    }
                    // `old` reads the invocation input, not the current
                    // working storage. A scalar input already has that
                    // identity; a projected field retains its exact
                    // root/path and asks the existing storage binding for
                    // the entry observation. Results and computed terms have
                    // no such input.
                    ExpressionNode::Call(call)
                        if self.builtin_call(call, symbols::BuiltinFunction::ContentOld) =>
                    {
                        if scope.subject.is_some() {
                            return Err(violation(
                                "old in a data or domain predicate, which has no invocation entry",
                            ));
                        }
                        let [argument] = table.expression_handles(call.arguments) else {
                            return Err(violation("old of other than one subject"));
                        };
                        let argument = *argument;
                        if let Some(logical) = scope.logical
                            && let Some((value, scalar)) = logical.input(typed, argument, true)?
                        {
                            break 'read (
                                ScalarTerm::value(value, scalar),
                                ValueType::plain(scalar),
                            );
                        }
                        let inputs = ClauseScope {
                            result: ResultTerm::Absent("result has no callable-entry value"),
                            formal_fields: true,
                            // Static substitutions are not invocation inputs.
                            // Resolve the authored subject against the actual
                            // formal roster, so a bound term cannot
                            // impersonate an input by reusing its numeric IDs.
                            bound: &[],
                            ..*scope
                        };
                        let (mut term, value_type) = self
                            .clause_term(id, &inputs, argument, ClauseUse::Scalar(expected))?
                            .scalar(id)?;
                        let is_input = match &mut term {
                            ScalarTerm::IntegerField { version, .. }
                            | ScalarTerm::BooleanField { version, .. }
                            | ScalarTerm::IeeeFloatField { version, .. } => {
                                *version = semantic_vocabulary::ContentPlaceVersion::Entry;
                                true
                            }
                            ScalarTerm::Value {
                                id: value,
                                scalar_type,
                            } => scope.slots.iter().zip(scope.values).any(|(slot, input)| {
                                !slot.erased
                                    && slot.borrowed.is_none()
                                    && *input == Some(*value)
                                    && slot.value_type == value_type
                                    && matches!(slot.value_type, ValueType::Scalar(declared, _)
                                            if declared == *scalar_type)
                            }),
                            _ => false,
                        };
                        if !is_input {
                            return Err(violation(
                                "old of a subject without an admitted invocation input",
                            ));
                        }
                        (term, value_type)
                    }
                    // `embed` makes a mathematical integer, which is no
                    // carrier value; a comparison with an `embed` on either
                    // side compares mathematical integers.
                    ExpressionNode::Call(call)
                        if self.builtin_call(call, symbols::BuiltinFunction::IntegerEmbed) =>
                    {
                        return Err(violation(
                            "embed where a carrier value is needed: it is a mathematical integer",
                        ));
                    }
                    ExpressionNode::Call(call) if call.layout_query.is_some() => {
                        let query = call
                            .layout_query
                            .as_deref()
                            .expect("matched a layout query");
                        if matches!(query, crate::source_state::expression::DataLayoutQueryRequest::LocationAlignment) {
                            let [operand] = table.expression_handles(call.arguments) else {
                                return Err(violation("location alignment needs one operand"));
                            };
                            let (root, path) = self.alignment_observation(id, scope, *operand)?;
                            let scalar = ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                                    .expect("u64 is valid"),
                            );
                            let term = ScalarTerm::structural_read(root, path, scalar)
                                .map_err(|_| identity("invalid alignment observation"))?;
                            break 'read (term, ValueType::plain(scalar));
                        }
                        let source = SourceOrigin::of(table.source_span(read));
                        let measured = self.layout_query(id, call, query, source)?;
                        let (
                            crate::body::ExpressionKind::ScalarApplication { application },
                            Some(ValueType::Scalar(scalar_type, qualification)),
                        ) = (measured.kind, measured.result)
                        else {
                            return Err(identity("layout query has no scalar application"));
                        };
                        (
                            ScalarTerm::Application {
                                application,
                                scalar_type,
                            },
                            ValueType::Scalar(scalar_type, qualification),
                        )
                    }
                    ExpressionNode::Call(_) => self
                        .clause_term(id, scope, read, ClauseUse::Value(None))?
                        .scalar(id)?,
                    ExpressionNode::Atomic(_) => {
                        return Err(reject(
                            id,
                            SourceOrigin::of(table.source_span(read)),
                            "an atomic operation cannot appear in a contract term",
                        ));
                    }
                    ExpressionNode::Range(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::ArrayLiteral(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::Borrow(_) => {
                        return Err(reject(
                            id,
                            SourceOrigin::of(table.source_span(read)),
                            "expression has no scalar carrier value term",
                        ));
                    }
                    ExpressionNode::SavedSubject(_) => {
                        return Err(identity("saved match subject outside its match"));
                    }
                    ExpressionNode::Block(_) => {
                        return Err(identity(
                            "block expression was not lowered at clause_term entry",
                        ));
                    }
                    // Open static type equalities (such as `Left == u8 || Left == u16`
                    // under an unpartitioned multi-way family) are valid generic clauses
                    // whose type operands have no scalar term in the rigid check form.
                    ExpressionNode::TypeExpression(_)
                    | ExpressionNode::Match(_)
                    | ExpressionNode::MachineValue(_)
                    | ExpressionNode::UndeterminedNaN(_) => {
                        return Err(unavailable("expression with no carrier value term"));
                    }
                    ExpressionNode::Unary(_) => {
                        return Err(identity("unhandled unary operator in a clause term"));
                    }
                }
            };
            self.complete_contract_operator(id, scope, expression, operands)?;
            return Ok(ClauseTerm::Scalar(term, value_type));
        }

        if let ExpressionNode::Call(call) = table.expression(expression)
            && typed
                .symbols
                .fixed_core_declaration_for_symbol(call.target_symbol)
                == Some(symbols::FixedCoreDeclaration::Identity)
        {
            return self
                .identity_clause(id, scope, expression, call)
                .map(ClauseTerm::Proposition);
        }
        if let ExpressionNode::Call(call) = table.expression(expression)
            && let Some(identity) = self.wrapped_identity(id, scope, expression, call)?
        {
            return Ok(ClauseTerm::Proposition(identity));
        }
        if matches!(usage, ClauseUse::ProofRelevantType | ClauseUse::Proposition)
            && let ExpressionNode::Call(call) = table.expression(expression)
            && let Some(sort) = self.mathematical_definition_sort(call.target_symbol)
            && (matches!(usage, ClauseUse::Proposition)
                || sort == symbols::FixedCoreDeclaration::Type)
        {
            return self
                .applied_definition(id, scope, call)
                .map(ClauseTerm::from_type);
        }
        if matches!(usage, ClauseUse::ProofRelevantType | ClauseUse::Proposition)
            && let ExpressionNode::Name(name) = table.expression(expression)
            && name.static_application.is_valid()
            && typed.symbols.fixed_core_declaration_for_symbol(name.symbol)
                == Some(symbols::FixedCoreDeclaration::Box)
        {
            let member = table
                .static_member(name.static_application)
                .ok_or_else(|| identity("foundation type without its member"))?;
            return self
                .foundation_type_clause(id, scope, expression, member, None)
                .map(ClauseTerm::Proposition);
        }
        if matches!(usage, ClauseUse::ProofRelevantType) {
            if let ExpressionNode::Call(call) = table.expression(expression)
                && typed
                    .proposition_definition_by_symbol(call.target_symbol)
                    .is_some()
            {
                return self
                    .named_proposition_call(id, scope, call)
                    .map(ClauseTerm::Proposition);
            }
            if let ExpressionNode::Name(name) = table.expression(expression)
                && !name.reserved_result_of.is_valid()
                && !name.static_application.is_valid()
                && table.name_path_members(name.members).len() == 1
                && let Some(body) = scope
                    .logical
                    .and_then(|scope| scope.type_argument(name.symbol))
            {
                return Ok(ClauseTerm::from_type(body.clone()));
            }
            return Err(violation("expected a proof-relevant mathematical type"));
        }
        // A static callback result-relation projection `F::ensures(a1, ..., an, r)`:
        // - Over an abstract callback binder (`MachineParameter`), emit the
        //   opaque per-invocation `DeclarationIdentity` proposition.
        // - Over a selected concrete machine (after Stage 04 specialization),
        //   substitute `(a1, ..., an, r)` into its published `ensures` clauses.
        if matches!(usage, ClauseUse::Proposition)
            && let ExpressionNode::Call(call) = table.expression(expression)
            && call.callback_result_relation.is_valid()
        {
            return self
                .callback_result_relation_proposition(id, scope, call)
                .map(ClauseTerm::Proposition);
        }
        // A compiler-synthesized structural comparison is proof-transparent
        // through its checked body (contracts.md, "Equality bridges and
        // comparison facts"): a clause naming it states its field
        // comparisons, as `a == b` does.
        if matches!(usage, ClauseUse::Proposition)
            && let ExpressionNode::Call(call) = table.expression(expression)
            && let Some(realization) = self.synthesized_comparison(id, scope, call)
        {
            return self
                .unfold_synthesized_comparison(id, scope, call, realization)
                .map(ClauseTerm::Proposition);
        }
        // A closed implementation's member, selected for a requirement that
        // vouches for it, is the computation its body performs.
        if matches!(usage, ClauseUse::Proposition)
            && !self.mathematical
            && let ExpressionNode::Call(call) = table.expression(expression)
            && let Some(member) = match self.realized_requirement_member(id, call)? {
                Some(member) => Some(member),
                None => self.sibling_realized_member(id, scope, call)?,
            }
        {
            let source = table.source_span(expression);
            let unfolded = self.unfold_machine(
                id,
                scope,
                source,
                table.expression_handles(call.arguments),
                call,
                member,
            )?;
            let term = self.within_clause_call(
                id,
                source,
                unfolded,
                true,
                |program, callee, body, expected, actual_places| {
                    let proposition = program.predicate_body(id, callee, body, expected)?;
                    Self::rebind_clause_proposition(id, &proposition, actual_places)
                        .map(|value| (ClauseTerm::Proposition(value), false))
                },
            )?;
            self.record_realized_definition(id, member)?;
            return Ok(term);
        }
        let bodyless = match table.expression(expression) {
            // A call the template left open is selected when it is unfolded.
            ExpressionNode::Call(call)
                if !call.receiver.is_valid() && call.target_symbol.is_valid() =>
            {
                typed
                    .bodyless_machine_signature(call.target_symbol)
                    .map_err(identity)?
            }
            _ => None,
        };
        // A row of the implementation being read, named by its requirement,
        // is the same abstract operation as its trait's requirement.
        let sibling = match table.expression(expression) {
            ExpressionNode::Call(call) if call.static_requirement_dispatch.is_some() => true,
            ExpressionNode::Call(call) if !call.receiver.is_valid() && bodyless.is_none() => self
                .contract_operator_owner(id, scope)
                .ok()
                .and_then(|owner| {
                    self.sibling_row(owner, call.target_symbol, call.authored_call_selection)
                })
                .or_else(|| self.witness_conformance_row(call.target_symbol))
                .is_some(),
            _ => false,
        };
        let substituted_sibling = matches!(
            table.expression(expression),
            ExpressionNode::Call(call)
                if !call.receiver.is_valid()
                    && self
                        .sibling_operations
                        .iter()
                        .any(|(req, _)| *req == call.target_symbol)
        );
        let selected_boundary_provider = match table.expression(expression) {
            ExpressionNode::Call(call) => {
                self.selected_boundary_provider_call(id, Some(table.source_span(expression)), call)?
            }
            _ => None,
        };
        let abstract_application = !substituted_sibling
            && selected_boundary_provider.is_none()
            && (bodyless.is_some()
                || sibling
                || matches!(table.expression(expression), ExpressionNode::Call(call)
                if call.receiver.is_valid() || (typed.symbols.symbols().nodes().is_valid(call.target_symbol)
                    && (typed.closed_requirement_application(call.target_symbol).is_some()
                        || typed.trait_definition_by_symbol(typed.symbols.get(call.target_symbol).parent).is_some()))));
        // A mathematical machine with a `bool` result is a definition of
        // the signature, so its proposition is that its result is true
        // (mathematical_bindings.md), never an unfolding of its body.
        let boolean_proposition = matches!(usage, ClauseUse::Proposition)
            && (abstract_application
                || match table.expression(expression) {
                    ExpressionNode::Call(call) if self.mathematical => {
                        match self.mathematical_function(call) {
                            Some(target) => {
                                self.mathematical_call_result(id, expression, call, target)?
                                    == ValueType::plain(ScalarType::Boolean)
                            }
                            None => false,
                        }
                    }
                    _ => false,
                });
        if boolean_proposition {
            // A proposition-valued use of a Boolean operation requires its
            // actual result to be true under the same declaration and inputs.
            let mut values = Vec::new();
            let boolean = ValueType::plain(ScalarType::Boolean);
            let left = self
                .clause_term(
                    id,
                    scope,
                    expression,
                    ClauseUse::Operand(boolean, &mut values),
                )?
                .operand(id)?;
            let right =
                u32::try_from(values.len()).map_err(|_| identity("clause term table overflow"))?;
            values.push(ClauseValue {
                carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
            });
            return Ok(ClauseTerm::Proposition(Proposition::DeclarationIdentity(
                semantic_vocabulary::ClauseIdentity {
                    values,
                    left,
                    right,
                },
            )));
        }
        let mut inferred = Vec::new();
        let reading_scalar = abstract_application && matches!(usage, ClauseUse::Value(_));
        let operands = match &mut usage {
            ClauseUse::Operand(expected, values) => Some((Some(*expected), &mut **values)),
            ClauseUse::Value(_) if reading_scalar => Some((None, &mut inferred)),
            ClauseUse::InferredOperand(values) if abstract_application => {
                Some((None, &mut **values))
            }
            _ => None,
        };
        if let Some((mut expected, values)) = operands {
            let operand = match (table.expression(expression), expected) {
                // The value a for-every definition being read binds.
                (ExpressionNode::Name(path), _)
                    if !path.static_application.is_valid()
                        && !path.reserved_result_of.is_valid()
                        && table.name_path_members(path.members).len() == 1
                        && self.universal_binder(path.symbol).is_some() =>
                {
                    let (place, value_type) = self
                        .universal_binder(path.symbol)
                        .expect("the guard found the binder");
                    if expected.is_some_and(|expected| expected != value_type) {
                        return Err(violation(
                            "for-every binder differs from the written carrier",
                        ));
                    }
                    expected = Some(value_type);
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        place,
                        Vec::new(),
                    ))
                }
                // A machine defined by cases over data that contains itself is
                // a function of the signature. The clause applies it by its
                // declaration; the kernel unfolds it, never this reader.
                (ExpressionNode::Call(call), _)
                    if self.mathematical && self.mathematical_function(call).is_some() =>
                {
                    let target = self
                        .mathematical_function(call)
                        .expect("the guard found the machine");
                    let applied = self.open_mathematical_callee(id, expression, call, target)?;
                    let (result, parameters) = if let Some(selected) = applied {
                        let selected = self.machine_signature(selected)?;
                        let result = selected
                            .result
                            .ok_or_else(|| identity("mathematical function call has no result"))?;
                        (result, selected.parameters.clone())
                    } else {
                        self.machine(target)?;
                        let (_, entry) = self.declaration(id, target)?;
                        let result = self.value_type(id, entry.return_type)?;
                        let parameters = typed
                            .state_parameters
                            .span(entry.parameters)
                            .ok_or_else(|| identity("clause application lost its parameters"))?
                            .iter()
                            .map(|formal| self.value_type(id, formal.type_reference))
                            .collect::<Checked<Vec<_>>>()?;
                        (result, parameters)
                    };
                    let origin = SourceOrigin::of(table.source_span(expression));
                    if expected.is_some_and(|expected| expected != result) {
                        return Err(crate::reject(
                            id,
                            origin,
                            "clause application result type differs from the expected carrier",
                        ));
                    }
                    expected = Some(result);
                    let actuals = table.expression_handles(call.arguments);
                    if parameters.len() != actuals.len() {
                        return Err(crate::reject(
                            id,
                            origin,
                            format!(
                                "clause application expects {} argument(s), got {}",
                                parameters.len(),
                                actuals.len()
                            ),
                        ));
                    }
                    let mut arguments = Vec::with_capacity(actuals.len());
                    // A machine argument is a function passed whole: a
                    // machine parameter or a concrete mathematical machine
                    // (`machine_argument`). Machine arguments come before
                    // the value arguments, as the generic machine's
                    // definition takes them.
                    if applied.is_none() && !call.machine_arguments.is_empty() {
                        let callee =
                            self.required_machine(id, target, "clause application target")?;
                        let required = self.required_callables(id, callee)?;
                        if required.len() != call.machine_arguments.len() {
                            return Err(crate::reject(
                                id,
                                origin,
                                format!(
                                    "generic mathematical machine expects {} machine argument(s), got {}",
                                    required.len(),
                                    call.machine_arguments.len()
                                ),
                            ));
                        }
                        for (argument, required) in call.machine_arguments.iter().zip(&required) {
                            arguments.push(
                                self.machine_argument(id, argument, required, values, origin)?,
                            );
                        }
                    }
                    for (ty, &actual) in parameters.into_iter().zip(actuals) {
                        arguments.push(
                            self.clause_term(id, scope, actual, ClauseUse::Operand(ty, values))?
                                .operand(id)?,
                        );
                    }
                    if let Some(selected) = applied {
                        ClauseOperand::MathematicalApplication {
                            machine: selected,
                            arguments,
                        }
                    } else {
                        ClauseOperand::Application {
                            declaration: ClauseDeclaration::Source {
                                member: (target.arena_index(), target.generation()),
                                supplier: None,
                            },
                            arguments,
                        }
                    }
                }
                // A case of such data is a declaration too: the clause applies
                // it to its fields in declared order.
                (ExpressionNode::StructLiteral(literal), _) if self.mathematical => {
                    let symbol = literal
                        .case_symbol
                        .filter(|symbol| symbol.is_valid() && literal.type_symbol.is_valid())
                        .ok_or_else(|| unavailable("clause constructor without a case"))?;
                    // A case of generic data is read at the application the
                    // literal constructs (`Seq::Empty` as a `Seq<u64>`), not
                    // at the declaration it names.
                    let application = [
                        literal.application_type,
                        table.constructed_value_type_reference(expression),
                    ]
                    .into_iter()
                    .find(|reference| reference.is_valid());
                    let constructed = match application {
                        Some(reference) => self.value_type(id, reference)?,
                        None => self.record(id, literal.type_symbol)?,
                    };
                    let ValueType::Record(record, ..) = constructed else {
                        return Err(identity("clause constructor of a scalar type"));
                    };
                    if self.self_containing.binary_search(&record).is_err() {
                        return Err(unavailable("clause constructor of data with storage"));
                    }
                    if expected.is_some_and(|expected| expected != constructed) {
                        return Err(violation(
                            "clause constructor differs from the written carrier",
                        ));
                    }
                    expected = Some(constructed);
                    let opened = crate::read::authority::Opened::constructing(record);
                    let case = self.case_position(id, opened, symbol)?;
                    let declared: Vec<ValueType> = self
                        .data_type(id, record)?
                        .cases()
                        .get(case)
                        .ok_or_else(|| identity("clause constructor lost its case"))?
                        .fields
                        .iter()
                        .map(|field| field.value_type)
                        .collect();
                    let mut fields = vec![None; declared.len()];
                    for authored in typed.expression_table.struct_fields(literal.fields) {
                        let position = match self.member_of(id, opened, authored.field_symbol)? {
                            crate::read::places::Member::Payload { case: owner, field }
                                if owner == case =>
                            {
                                field
                            }
                            _ => {
                                return Err(violation(
                                    "clause constructor names a field of another case",
                                ));
                            }
                        };
                        let term = self
                            .clause_term(
                                id,
                                scope,
                                authored.value,
                                ClauseUse::Operand(declared[position], values),
                            )?
                            .operand(id)?;
                        if fields[position].replace(term).is_some() {
                            return Err(violation("clause constructor names a field twice"));
                        }
                    }
                    ClauseOperand::Application {
                        declaration: ClauseDeclaration::Source {
                            member: (symbol.arena_index(), symbol.generation()),
                            supplier: None,
                        },
                        arguments: fields
                            .into_iter()
                            .collect::<Option<_>>()
                            .ok_or_else(|| violation("clause constructor misses a field"))?,
                    }
                }
                // An ordinary machine with a body that returns data is the
                // value its body returns at these arguments, as a scalar
                // call already is (`unfold`): `f(a)` in `Identity::<D>(f(a),
                // f(b))` names what `f` returns for `a`. Its body is read
                // as this operand in the callee's scope, and every input
                // it names is then the caller's argument for that formal.
                (ExpressionNode::Call(call), Some(written))
                    if !abstract_application
                        && !substituted_sibling
                        && !self.mathematical
                        && !call.receiver.is_valid()
                        && matches!(written, ValueType::Record(..))
                        && typed.symbols.symbols().nodes().is_valid(call.target_symbol)
                        && matches!(
                            typed.symbols.get(call.target_symbol).kind,
                            SymbolKind::Machine | SymbolKind::State
                        ) =>
                {
                    let source = table.source_span(expression);
                    let unfolded = self.unfold(
                        id,
                        scope,
                        source,
                        table.expression_handles(call.arguments),
                        call,
                    )?;
                    let first = values.len();
                    let position = self.within_clause_call(
                        id,
                        source,
                        unfolded,
                        false,
                        |program, callee, body, result, actual_places| {
                            if result != written {
                                return Err(crate::reject(
                                    id,
                                    SourceOrigin::of(source),
                                    "clause application result type differs from the expected carrier",
                                ));
                            }
                            let position = match body {
                                Some(body) => program
                                    .clause_term(
                                        id,
                                        callee,
                                        body,
                                        ClauseUse::Operand(result, values),
                                    )?
                                    .operand(id)?,
                                None => {
                                    let mut positions = program
                                        .with_value_dispatch(
                                            id,
                                            callee,
                                            callee.owner,
                                            true,
                                            |program, local_scope, expr, _premise| {
                                                program
                                                    .clause_term(
                                                        id,
                                                        local_scope,
                                                        expr,
                                                        ClauseUse::Operand(result, values),
                                                    )?
                                                    .operand(id)
                                            },
                                        )?
                                        .filter(|positions| positions.len() == 1)
                                        .ok_or_else(|| {
                                            unavailable(
                                                "called value machine in a clause is not one expression",
                                            )
                                        })?;
                                    positions.pop().expect("single operand arm")
                                }
                            };
                            // The operands the body added name the callee's
                            // formals; the caller's table holds them at the
                            // caller's arguments.
                            let added = values.split_off(first);
                            if added.iter().any(|value| {
                                matches!(value.operand, ClauseOperand::FloatMeaning(_))
                            }) {
                                return Err(unavailable(
                                    "called value machine in a clause returns data through a float meaning",
                                ));
                            }
                            let rebound = Self::rebind_clause_proposition(
                                id,
                                &Proposition::DeclarationIdentity(
                                    semantic_vocabulary::ClauseIdentity {
                                        values: added,
                                        left: 0,
                                        right: 0,
                                    },
                                ),
                                actual_places,
                            )?;
                            let Proposition::DeclarationIdentity(rebound) = &rebound else {
                                return Err(identity("clause operand lost its Identity table"));
                            };
                            values.extend(rebound.values.iter().cloned());
                            Ok((position, false))
                        },
                    )?;
                    return Ok(ClauseTerm::Operand(position));
                }
                (ExpressionNode::Call(call), carrier)
                    if abstract_application || carrier.is_none_or(|ty| ty.scalar().is_none()) =>
                {
                    let mut target = call.target_symbol;
                    if !typed.symbols.symbols().nodes().is_valid(target) {
                        return Err(identity("clause application lost its selected declaration"));
                    }
                    let owner = self.contract_operator_owner(id, scope)?;
                    // A member of an implementation names another row by its
                    // requirement, such as `equals` in a law of an equality
                    // evidence implementation. Typing calls that row's
                    // member; the clause names the row, exactly as
                    // `Implementation::equals(..)` would.
                    let sibling = match &call.static_requirement_dispatch {
                        Some(dispatch) => Some(self.dispatched_row(id, dispatch)?),
                        None => (!call.receiver.is_valid())
                            .then(|| {
                                self.sibling_row(owner, target, call.authored_call_selection)
                                    .or_else(|| self.witness_conformance_row(target))
                            })
                            .flatten(),
                    };
                    if let Some((requirement, _)) = sibling {
                        target = requirement;
                    }
                    let invocation = self.static_invocation(
                        crate::source_state::references::StaticArgumentCall::Expression(
                            expression, call,
                        ),
                    );
                    // A copied requirement call keeps its selected row as
                    // its dispatch, which `dispatched_row` already read.
                    let unsupported = match call.static_requirement_dispatch {
                        Some(_) => {
                            call.runtime_call.is_some()
                                || call.build_selection.is_valid()
                                || call.quotient_operation.is_some()
                                || call.private_layout_operation.is_some()
                                || call.installed_interrupt_operation.is_some()
                                || call.layout_query.is_some()
                                || call.native_code_layout.is_some()
                                || call.requirement_application.is_valid()
                                || call.exact_coercion_target.is_valid()
                                || call.static_machine_parameter.is_valid()
                                || !call.evidence_arguments.is_empty()
                        }
                        None => invocation.unsupported,
                    };
                    if call.operational_acknowledgement.acknowledges_suspend
                        || call.operational_acknowledgement.acknowledges_block
                        || !call.evidence_arguments.is_empty()
                    {
                        return Err(violation(
                            "clause application has another dispatch or effect",
                        ));
                    }
                    if unsupported {
                        return Err(identity(
                            "clause application has another dispatch or effect",
                        ));
                    }
                    // The author selected the parameter's placeholder, which
                    // the dispatch replaced by the row it selects.
                    if call.static_requirement_dispatch.is_none() {
                        self.direct_selection(
                            id,
                            target,
                            call.authored_call_selection,
                            call.authored_call_binding,
                        )?;
                    }
                    let receiver = table.name_path_node(call.receiver).map(|name| name.symbol);
                    if call.receiver.is_valid() && receiver.is_none() {
                        return Err(unavailable(
                            "clause application has no selected static receiver",
                        ));
                    }
                    let parameter = self.callable_parameter(target);
                    let supplier = receiver
                        .or(sibling.map(|(_, conformance)| conformance))
                        .or(self.clause_supplier)
                        .filter(|_| bodyless.is_none() && parameter.is_none());
                    let evidence = if let Some(binder) = supplier.filter(|binder| {
                        typed.symbols.get(*binder).kind == SymbolKind::ConformanceParameter
                    }) {
                        let lexical = typed.symbols.get(binder).parent;
                        if receiver.is_some() {
                            typed
                                .evidence_bound_requirement(
                                    self.machine_symbol(id)?,
                                    binder,
                                    target,
                                )
                                .map_err(|why| crate::read::unavailable(id, why))?
                                .map(|required| (required.signature, required.application))
                        } else {
                            let law = typed
                                .evidence_bound_requirement(
                                    lexical,
                                    binder,
                                    self.machine_symbol(id)?,
                                )
                                .map_err(|why| crate::read::unavailable(id, why))?;
                            law.and_then(|law| {
                                let member = typed
                                    .closed_requirement_application(target)
                                    .map_or(target, |row| row.template);
                                let application = law
                                    .application
                                    .declaring_scope(typed, typed.symbols.get(member).parent)?;
                                let signature = typed.trait_machine_signature_by_symbol(
                                    application.declaration,
                                    member,
                                )?;
                                Some((signature, application))
                            })
                        }
                        .ok_or_else(|| {
                            unavailable("clause comparison is outside its evidence bound")
                        })
                        .map(Some)?
                    } else {
                        None
                    };
                    let member = bodyless
                        .as_ref()
                        .map(|(machine, _)| *machine)
                        .or_else(|| {
                            evidence.as_ref().map(|(signature, _)| {
                                typed
                                    .closed_requirement_application(signature.symbol)
                                    .map_or(signature.symbol, |row| row.template)
                            })
                        })
                        .unwrap_or_else(|| {
                            typed
                                .closed_requirement_application(target)
                                .map_or(target, |row| row.template)
                        });
                    let realization = supplier
                        .and_then(|supplier| self.closed_conformance_requirement(supplier, target))
                        .transpose()
                        .map_err(unavailable)?;
                    let mut inherited = None;
                    let signature = if let Some(parameter) = parameter {
                        Some(parameter)
                    } else if let Some((_, signature)) = &bodyless {
                        Some(signature)
                    } else if let Some(realization) = &realization {
                        Some(realization)
                    } else if let Some((signature, application)) = &evidence {
                        inherited = Some(application.clone());
                        Some(*signature)
                    } else if let Some(supplier) = supplier {
                        let lexical = typed.symbols.get(supplier).parent;
                        // A law cited through a record of the citing
                        // machine (`Agreement::encode_valid` with `Encode`
                        // for its binder) reads that machine's record in the
                        // machine's own scope.
                        let record_scope = if lexical != owner && self.clause_supplier.is_some() {
                            lexical
                        } else {
                            owner
                        };
                        if receiver.is_some()
                            && typed
                                .static_record_parameter_schema(record_scope, supplier)
                                .map_err(|_| {
                                    identity("clause application uses a foreign record")
                                })?
                                .is_none()
                        {
                            return Err(unavailable("clause application has no record in scope"));
                        }
                        typed
                            .static_record_bound_requirement(lexical, supplier, target)
                            .map_err(|_| {
                                identity("clause application lost its applied requirement")
                            })?
                            .map(|required| required.signature)
                    } else {
                        let owner = typed
                            .closed_requirement_application(owner)
                            .map_or(owner, |row| row.template);
                        let schema = typed.symbols.get(member).parent;
                        // A law of a trait may name an operation of a trait
                        // it inherits, such as `equals` from `Equatable<T>`
                        // in an equality evidence trait.
                        let declaring = typed.symbols.get(owner).parent;
                        if declaring == schema {
                            typed.trait_definition_by_symbol(schema).and_then(|schema| {
                                typed.trait_machine_signature_by_symbol(schema, target)
                            })
                        } else {
                            // Its signature is the inherited row, read at
                            // the arguments the inheriting trait gives it.
                            let own = typed.trait_definition_by_symbol(declaring).ok_or_else(|| {
                                identity("clause operation has no supplying declaration")
                            })?;
                            inherited = Some(
                                crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(own)
                                    .declaring_scope(typed, schema)
                                    .ok_or_else(|| {
                                        identity("clause operation has no supplying declaration")
                                    })?,
                            );
                            typed.trait_definition_by_symbol(schema).and_then(|schema| {
                                typed.trait_machine_signature_by_symbol(schema, target)
                            })
                        }
                    }
                    .ok_or_else(|| {
                        identity("clause application has no requirement signature")
                    })?;
                    let mut envelope = self.static_envelope(id, signature, false)?;
                    // A selected member that writes no `reaches` is bounded
                    // by its requirement's written ceiling, whose row
                    // `closed_conformance_requirement` already carries.
                    if realization.is_some()
                        && matches!(
                            envelope.service_reach,
                            crate::callables::static_contracts::SourceServiceCeiling::Open
                        )
                        && crate::publication::reach::has_authored_ceiling(typed, id, target)?
                    {
                        envelope.service_reach =
                            crate::callables::static_contracts::SourceServiceCeiling::Closed(
                                crate::read::services::finite_reach(
                                    typed,
                                    id,
                                    signature.service_reach_row,
                                )?,
                            );
                    }
                    // A machine parameter of a mathematical machine takes
                    // and returns data that has no layout, so no machine
                    // that fits it runs anywhere: it reaches no service and
                    // has no crash route to declare. What it must promise is
                    // that it terminates, since a clause gives its call a
                    // value.
                    let runs = parameter.is_none();
                    // A law of an equality evidence trait names the
                    // comparison it inherits from `Equatable<T>` before any
                    // implementation supplies it. Each satisfier's
                    // `equals` is read against these same clauses with its
                    // own envelope, so the abstract row needs none here.
                    let evidence_law =
                        parameter.is_none() && bodyless.is_none() && realization.is_none() && {
                            use language_core::sealed_intrinsics::SealedIntrinsic::{
                                EqualityEvidence, EqualityProtocol,
                            };
                            let symbols = &typed.symbols;
                            let declaring = typed
                                .closed_requirement_application(owner)
                                .map_or(owner, |row| row.template);
                            let owns_law = supplier.is_none()
                                && symbols.sealed_intrinsic(symbols.get(declaring).parent)
                                    == Some(EqualityEvidence);
                            let bound_supplies_law = supplier.is_some_and(|binder| {
                                let from_conformance = evidence.is_some()
                                    && typed
                                        .machine_by_symbol(symbols.get(binder).parent)
                                        .is_some_and(|machine| {
                                            machine.conformance_bounds.iter().any(|bound| {
                                                bound.binder == binder
                                                    && symbols.sealed_intrinsic(bound.trait_symbol)
                                                        == Some(EqualityEvidence)
                                            })
                                        });
                                let from_static_record = typed
                                    .static_record_parameter_schema(
                                        symbols.get(binder).parent,
                                        binder,
                                    )
                                    .ok()
                                    .flatten()
                                    .is_some_and(|schema| {
                                        symbols.sealed_intrinsic(schema.declaration.symbol)
                                            == Some(EqualityEvidence)
                                    });
                                from_conformance || from_static_record
                            });
                            (owns_law || bound_supplies_law)
                                && symbols.sealed_intrinsic(symbols.get(member).parent)
                                    == Some(EqualityProtocol)
                        };
                    if call.runtime_call.is_some() || call.build_selection.is_valid() {
                        return Err(identity(
                            "clause application has a runtime or build dispatch",
                        ));
                    }
                    let Some(contracts) = typed.signature_contracts.span(signature.contracts)
                    else {
                        return Err(identity("clause application lost its signature contracts"));
                    };
                    if !evidence_law
                        && ((runs
                            && (!matches!(envelope.service_reach, crate::callables::static_contracts::SourceServiceCeiling::Closed(ref row) if row.is_empty())
                                || !envelope.invocations.is_empty()
                                || !signature.contract_axes.declares_no_crash_route()))
                            || !matches!(envelope.termination, terminal_psi::TerminalCallableTermination::Terminates { ref premises } if premises.is_empty())
                            || envelope.suspends
                            || envelope.blocks)
                        // What the operation ensures adds nothing a clause
                        // relies on; a precondition would make it partial.
                        || contracts.iter().any(|contract| {
                            !matches!(
                                contract.kind,
                                crate::source_state::signature::SignatureContractKind::Ensures
                            )
                        })
                    {
                        return Err(violation(
                            "clause application needs an unconditional pure and total operation",
                        ));
                    }
                    if !call.machine_arguments.is_empty() {
                        return Err(unavailable(
                            "clause application needs an unconditional pure and total operation",
                        ));
                    }
                    let result = self.value_type(id, signature.return_type)?;
                    if expected.is_some_and(|expected| expected != result) {
                        return Err(crate::reject(
                            id,
                            origin,
                            "clause application result type differs from the expected carrier",
                        ));
                    }
                    expected = Some(result);
                    let parameters = typed
                        .state_parameters
                        .span(signature.parameters)
                        .ok_or_else(|| identity("clause application lost its parameters"))?;
                    let actuals = table.expression_handles(call.arguments);
                    if parameters.len() != actuals.len() {
                        return Err(crate::reject(
                            id,
                            origin,
                            format!(
                                "clause application expects {} argument(s), got {}",
                                parameters.len(),
                                actuals.len()
                            ),
                        ));
                    }
                    let mut arguments = Vec::with_capacity(actuals.len());
                    for (formal, &actual) in parameters.iter().zip(actuals) {
                        // A shared borrowed formal (`left: @T`) observes the
                        // lent value, so its operand is that value at `T`.
                        let observed = match typed
                            .type_reference_table
                            .type_reference(formal.type_reference)
                        {
                            crate::source_state::types::TypeReferenceNode::Reference {
                                referee,
                                access: language_core::ReferenceAccess::Shared,
                                ..
                            } if !formal.is_mutable => *referee,
                            crate::source_state::types::TypeReferenceNode::Reference { .. } => {
                                return Err(violation(
                                    "clause application lends a value for change",
                                ));
                            }
                            _ => formal.type_reference,
                        };
                        let observed = inherited
                            .as_ref()
                            .map_or(observed, |scope| scope.argument_reference(typed, observed));
                        let ty = self.value_type(id, observed)?;
                        arguments.push(
                            self.clause_term(id, scope, actual, ClauseUse::Operand(ty, values))?
                                .operand(id)?,
                        );
                    }
                    let declaration = if let (Some(supplier), Some(realization)) =
                        (supplier, &realization)
                    {
                        self.selected_clause_declaration(id, supplier, member, realization.symbol)?
                    } else {
                        ClauseDeclaration::Source {
                            member: (member.arena_index(), member.generation()),
                            supplier: supplier
                                .map(|symbol| (symbol.arena_index(), symbol.generation())),
                        }
                    };
                    if let Some(supplier) = supplier {
                        let callee_symbol = realization
                            .as_ref()
                            .map_or(member, |realization| realization.symbol);
                        let carriers = arguments
                            .iter()
                            .map(|&argument| {
                                values.get(argument as usize).map(|value| value.carrier)
                            })
                            .collect::<Option<Vec<_>>>()
                            .ok_or_else(|| identity("clause application lost an operand"))?;
                        self.record_applied_operation(
                            id,
                            (supplier, member, callee_symbol),
                            declaration,
                            parameters,
                            &carriers,
                            result,
                        )?;
                    }
                    ClauseOperand::Application {
                        declaration,
                        arguments,
                    }
                }
                // A mathematical function argument is the bound term, or the
                // projection holding it. It has no integer-like scalar read.
                (_, Some(expected))
                    if expected.scalar().is_some()
                        && !(self.mathematical
                            && matches!(expected.scalar(), Some(ScalarType::Callable(_)))) =>
                {
                    let (term, actual) = self
                        .clause_term(id, scope, expression, ClauseUse::Scalar(expected.scalar()))?
                        .scalar(id)?;
                    if expected != actual {
                        return Err(violation(
                            "Identity operand differs from the written carrier",
                        ));
                    }
                    ClauseOperand::Scalar(term)
                }
                // An index or payload value of a family indexed by data
                // values (`families`): the input that stands for it.
                (ExpressionNode::Name(path), Some(expected))
                    if !path.static_application.is_valid()
                        && let Some((_, ty, subject)) = self
                            .data_indices
                            .iter()
                            .find(|(symbol, ..)| *symbol == path.symbol) =>
                {
                    if *ty != expected {
                        return Err(violation(
                            "Identity operand differs from the written carrier",
                        ));
                    }
                    ClauseOperand::Input(subject.clone())
                }
                (ExpressionNode::Name(path), Some(expected))
                    if path.reserved_result_of.is_valid()
                        || scope.subject.is_some_and(|subject| {
                            subject.symbol == path.symbol
                                || (self.mathematical && subject.bare_fields)
                        }) =>
                {
                    let (root, path, ty) = self
                        .projected(id, scope, expression)?
                        .ok_or_else(|| unavailable("Identity operand has no bound subject"))?;
                    if ty != expected {
                        return Err(violation(
                            "Identity subject differs from the written carrier",
                        ));
                    }
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        root, path,
                    ))
                }
                (ExpressionNode::Name(path), Some(expected))
                    if !path.static_application.is_valid()
                        && !path.reserved_result_of.is_valid()
                        && table.name_path_members(path.members).len() == 1 =>
                {
                    let (position, slot) = scope
                        .slots
                        .iter()
                        .enumerate()
                        .find(|(_, slot)| slot.symbol == path.symbol)
                        .ok_or_else(|| unavailable("Identity operand has no bound formal"))?;
                    let borrowed_ok = match slot.borrowed {
                        None => true,
                        Some(language_core::ReferenceAccess::Shared) => !slot.erased,
                        Some(
                            language_core::ReferenceAccess::Mutable
                            | language_core::ReferenceAccess::WriteOnly,
                        ) => false,
                    };
                    if slot.value_type != expected {
                        return Err(violation(
                            "Identity operand differs from the written carrier",
                        ));
                    }
                    if !borrowed_ok {
                        return Err(unavailable(
                            "Identity operand has no exact input observation",
                        ));
                    }
                    if matches!(
                        expected,
                        ValueType::Rigid(_) | ValueType::Scalar(ScalarType::Callable(_), _)
                    ) {
                        ClauseOperand::Formal(
                            u32::try_from(position)
                                .map_err(|_| identity("formal ordinal overflow"))?,
                        )
                    } else {
                        ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                            formal_place(id, scope.slots, position)?,
                            Vec::new(),
                        ))
                    }
                }
                // A shared borrow handed to an operation that observes it,
                // as `a == b` lends both operands to the selected `equals`,
                // names the value it observes: a by-value formal itself, or
                // the referent at a borrowed formal's place, read at the
                // clause's point like `$a`.
                (ExpressionNode::Borrow(borrow), Some(expected))
                    if !self.mathematical
                        && borrow.access == language_core::ReferenceAccess::Shared =>
                {
                    let target = borrow.target;
                    if let ExpressionNode::Name(path) = table.expression(target)
                        && !path.static_application.is_valid()
                        && !path.reserved_result_of.is_valid()
                        && table.name_path_members(path.members).len() == 1
                        && let Some((position, slot)) = scope
                            .slots
                            .iter()
                            .enumerate()
                            .find(|(_, slot)| slot.symbol == path.symbol)
                        && slot.borrowed.is_some()
                    {
                        // As for `$a` below: only a shared loan keeps the
                        // referent the clause names.
                        if slot.value_type != expected {
                            return Err(violation(
                                "Identity operand differs from the written carrier",
                            ));
                        }
                        if slot.borrowed.as_ref().is_some_and(|borrowed| {
                            *borrowed != language_core::ReferenceAccess::Shared
                        }) || slot.erased
                            || matches!(expected, ValueType::Rigid(_))
                        {
                            return Err(unavailable(
                                "Identity operand has no exact input observation",
                            ));
                        }
                        ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                            formal_place(id, scope.slots, position)?,
                            Vec::new(),
                        ))
                    } else {
                        return self.clause_term(
                            id,
                            scope,
                            target,
                            ClauseUse::Operand(expected, values),
                        );
                    }
                }
                // Explicit dereference (`$a`) of a borrowed structural formal
                // names the referent's value at that formal's place.
                (ExpressionNode::Unary(unary), Some(expected))
                    if !self.mathematical
                        && matches!(unary.operator, UnaryOperator::Dereference)
                        && let ExpressionNode::Name(path) = table.expression(unary.operand)
                        && !path.static_application.is_valid()
                        && !path.reserved_result_of.is_valid()
                        && table.name_path_members(path.members).len() == 1 =>
                {
                    let (position, slot) = scope
                        .slots
                        .iter()
                        .enumerate()
                        .find(|(_, slot)| slot.symbol == path.symbol)
                        .ok_or_else(|| unavailable("Identity operand has no bound formal"))?;
                    // The Input is the referent at entry. Only a shared loan
                    // keeps it there: the machine may write through a
                    // `@mutable` formal, after which a fact about the entry
                    // value says nothing of the referent a call observes.
                    if slot.borrowed.is_none() {
                        return Err(violation(
                            "dereference of other than a borrowed formal in a clause",
                        ));
                    }
                    if slot.value_type != expected {
                        return Err(violation(
                            "Identity operand differs from the written carrier",
                        ));
                    }
                    if slot.borrowed != Some(language_core::ReferenceAccess::Shared) {
                        return Err(unavailable(
                            "Identity operand has no exact input observation",
                        ));
                    }
                    let owner = self.contract_operator_owner(id, scope)?;
                    self.complete_anonymous_operators(id, owner, &[expression])?;
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        formal_place(id, scope.slots, position)?,
                        Vec::new(),
                    ))
                }
                // A value enters a quotient by `as`: its class is the
                // quotient's declaration applied to it.
                (ExpressionNode::Cast(cast), Some(expected))
                    if self.mathematical && self.quotient_of(expected).is_some() =>
                {
                    let quotient = self.quotient_of(expected).expect("the guard found it");
                    let (declaration, carrier) =
                        (quotient.declaration, ValueType::record(quotient.carrier));
                    if self.value_type(id, cast.target_type)? != expected {
                        return Err(violation(
                            "Identity operand differs from the written carrier",
                        ));
                    }
                    let value = self
                        .clause_term(id, scope, cast.value, ClauseUse::Operand(carrier, values))?
                        .operand(id)?;
                    ClauseOperand::Application {
                        declaration: ClauseDeclaration::Source {
                            member: (declaration.arena_index(), declaration.generation()),
                            supplier: None,
                        },
                        arguments: vec![value],
                    }
                }
                // A field of data that has storage is the input's value at
                // that field path; the checker projects it from the record.
                (ExpressionNode::Member(_), Some(expected)) if !self.mathematical => {
                    let (root, mut path, mut ty) = self
                        .read_projection(id, scope, expression, None)?
                        .ok_or_else(|| {
                            unavailable("Identity operand has no term at its written carrier")
                        })?;
                    // A field holding a shared reference, passed to a
                    // borrowed formal, is its referent, as a borrowed formal
                    // named bare is: the shared loan keeps the referent fixed.
                    if ty != expected
                        && let ValueType::Record(_, _, regions) = ty
                        && let Some(record) = self.opened(id, Some(ty), Access::Read)?
                        && matches!(
                            self.data_type(id, record.record())?.shape,
                            crate::StorageShape::Reference {
                                access: terminal_psi::StructuralAccess::SharedBorrow,
                                ..
                            }
                        )
                    {
                        let (referent, inner) =
                            self.through_shared_referent(id, &mut path, record, regions)?;
                        ty = ValueType::Record(referent.record(), Qualification::NONE, inner);
                    }
                    let path =
                        crate::read::contracts::static_read_path(&path).ok_or_else(|| {
                            unavailable("dynamic selection used as a static structural subject")
                        })?;
                    if ty != expected {
                        return Err(violation(
                            "Identity operand differs from the written carrier",
                        ));
                    }
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        root, path,
                    ))
                }
                // A data payload of a family's case, in the family's own
                // clause (`self.rest` of a derivation): the input at the
                // case's field, as an integer payload is its scalar there.
                (ExpressionNode::Member(_), Some(expected))
                    if self.mathematical
                        && scope.subject.is_some_and(|subject| {
                            matches!(subject.value_type, ValueType::Record(record, ..)
                                if self.families.iter().any(|family| family.record == record))
                        }) =>
                {
                    let (root, path, ty) =
                        self.projected(id, scope, expression)?.ok_or_else(|| {
                            unavailable("Identity operand has no term at its written carrier")
                        })?;
                    if ty != expected {
                        return Err(violation(
                            "Identity operand differs from the written carrier",
                        ));
                    }
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        root, path,
                    ))
                }
                // A field of a value is the field's declaration applied to
                // that value, whatever the value is: a formal, a call or
                // another field.
                (ExpressionNode::Member(member), Some(expected)) if self.mathematical => {
                    let selected = member.selection.field_symbol();
                    // The field's declaration says whose field it is. A
                    // field of a call of a machine parameter has no such
                    // selection: the call's declared result is the record,
                    // and the field is the one of that name.
                    let owner = if selected.is_valid() {
                        typed.symbols.get(selected).parent
                    } else {
                        SymbolHandle::invalid()
                    };
                    // A field of generic data is the same declaration in every
                    // application; the receiver's own type says which one.
                    let generic = selected.is_valid()
                        && typed
                            .unique_data_definition_by_symbol(owner)
                            .is_some_and(|data| !data.type_parameters.is_empty());
                    let receiver = if generic {
                        self.clause_receiver_type(id, scope, member.receiver)?
                            .ok_or_else(|| {
                                unavailable(
                                    "field of generic data whose receiver has no known type",
                                )
                            })?
                    } else if selected.is_valid() {
                        self.record(id, owner)?
                    } else {
                        match table.expression(member.receiver) {
                            ExpressionNode::Call(call) => {
                                let signature =
                                    self.callable_parameter(call.target_symbol).ok_or_else(
                                        || identity("clause member without a field symbol"),
                                    )?;
                                self.value_type(id, signature.return_type)?
                            }
                            _ => return Err(identity("clause member without a field symbol")),
                        }
                    };
                    let opened = self
                        .opened(id, Some(receiver), Access::Read)?
                        .ok_or_else(|| violation("member of something that is not data"))?;
                    let (field, position) = if selected.is_valid() {
                        let crate::read::places::Member::Field(position) =
                            self.member_of(id, opened, selected)?
                        else {
                            return Err(violation("clause member of one case of its data"));
                        };
                        (selected, position)
                    } else {
                        let position = self
                            .data_type(id, opened.record())?
                            .fields()
                            .iter()
                            .position(|field| field.identity == member.member.as_str())
                            .ok_or_else(|| {
                                violation("clause member names no field of its record")
                            })?;
                        let field = terminal_check_tables::row(
                            &self.record_sources,
                            opened.record(),
                            id,
                            Construct::Machine,
                        )?
                        .fields
                        .get(position)
                        .copied()
                        .ok_or_else(|| identity("clause member names no field of its record"))?;
                        (field, position)
                    };
                    if self.data_type(id, opened.record())?.fields()[position].value_type
                        != expected
                    {
                        return Err(violation(
                            "Identity operand differs from the written carrier",
                        ));
                    }
                    let value = self
                        .clause_term(
                            id,
                            scope,
                            member.receiver,
                            ClauseUse::Operand(receiver, values),
                        )?
                        .operand(id)?;
                    ClauseOperand::Application {
                        declaration: ClauseDeclaration::Source {
                            member: (field.arena_index(), field.generation()),
                            supplier: None,
                        },
                        arguments: vec![value],
                    }
                }
                // The class of a value of data that has storage is the
                // quotient's declaration applied to it: an opaque value of
                // the quotient, equal to another class only by what the
                // checker proves (`QuotientSoundness`).
                (ExpressionNode::Cast(cast), Some(expected))
                    if !self.mathematical && self.executable_quotient_of(expected).is_some() =>
                {
                    let quotient = self
                        .executable_quotient_of(expected)
                        .expect("the guard found it");
                    let (declaration, carrier) = (quotient.declaration, quotient.carrier);
                    if self.value_type(id, cast.target_type)? != expected {
                        return Err(violation(
                            "Identity operand differs from the written carrier",
                        ));
                    }
                    let value = self
                        .clause_term(id, scope, cast.value, ClauseUse::Operand(carrier, values))?
                        .operand(id)?;
                    ClauseOperand::Application {
                        declaration: ClauseDeclaration::Source {
                            member: (declaration.arena_index(), declaration.generation()),
                            supplier: None,
                        },
                        arguments: vec![value],
                    }
                }
                // A record or case literal of data with storage is that data
                // built from its fields' operands in declared order. Every
                // field is written (no `..`) and none is erased, so the
                // operands determine the whole value.
                (ExpressionNode::StructLiteral(literal), Some(written)) if !self.mathematical => {
                    let constructed = [
                        literal.application_type,
                        table.constructed_value_type_reference(expression),
                    ]
                    .into_iter()
                    .find(|reference| reference.is_valid())
                    .map(|reference| self.value_type(id, reference))
                    .transpose()?
                    .unwrap_or(written);
                    if constructed != written {
                        return Err(violation(
                            "Identity operand differs from the written carrier",
                        ));
                    }
                    let ValueType::Record(record, ..) = written else {
                        return Err(violation("clause constructor of a scalar type"));
                    };
                    if literal.zero_omitted_fields || literal.package.is_some() {
                        return Err(unavailable(
                            "clause constructor with omitted or package-hidden fields",
                        ));
                    }
                    let data = self.data_type(id, record)?;
                    if !self.source(id, record)?.erased.is_empty() {
                        return Err(unavailable("clause constructor of data with erased fields"));
                    }
                    let opened = crate::read::authority::Opened::constructing(record);
                    let (case, declared): (Option<usize>, Vec<ValueType>) =
                        match literal.case_symbol.filter(|symbol| symbol.is_valid()) {
                            Some(symbol) => {
                                let case = self.case_position(id, opened, symbol)?;
                                let fields = data
                                    .cases()
                                    .get(case)
                                    .ok_or_else(|| identity("clause constructor lost its case"))?
                                    .fields
                                    .iter()
                                    .map(|field| field.value_type)
                                    .collect();
                                (Some(case), fields)
                            }
                            None => (
                                None,
                                data.fields().iter().map(|field| field.value_type).collect(),
                            ),
                        };
                    let case_id = match case {
                        Some(case) => Some(
                            self.data_type(id, record)?
                                .cases()
                                .get(case)
                                .ok_or_else(|| identity("clause constructor lost its case"))?
                                .id,
                        ),
                        None => None,
                    };
                    let mut fields = vec![None; declared.len()];
                    for authored in typed.expression_table.struct_fields(literal.fields) {
                        let position =
                            match (self.member_of(id, opened, authored.field_symbol)?, case) {
                                (crate::read::places::Member::Field(field), None) => field,
                                (
                                    crate::read::places::Member::Payload { case: owner, field },
                                    Some(case),
                                ) if owner == case => field,
                                _ => {
                                    return Err(violation(
                                        "clause constructor names a field of another case",
                                    ));
                                }
                            };
                        let term = self
                            .clause_term(
                                id,
                                scope,
                                authored.value,
                                ClauseUse::Operand(declared[position], values),
                            )?
                            .operand(id)?;
                        if fields[position].replace(term).is_some() {
                            return Err(violation("clause constructor names a field twice"));
                        }
                    }
                    ClauseOperand::Construction {
                        case: case_id,
                        arguments: fields
                            .into_iter()
                            .collect::<Option<_>>()
                            .ok_or_else(|| violation("clause constructor misses a field"))?,
                    }
                }
                _ => {
                    return Err(unavailable(
                        "Identity operand has no term at its written carrier",
                    ));
                }
            };
            let expected = expected.ok_or_else(|| identity("clause operand lost its type"))?;
            let carrier = match expected {
                ValueType::Rigid(parameter) => ClauseCarrier::Parameter(parameter.0),
                ValueType::Record(record, _, _) => {
                    match self.records.get(record).map(|record| &record.shape) {
                        Some(crate::StorageShape::TypeParameter(parameter)) => {
                            ClauseCarrier::Parameter(parameter.0)
                        }
                        Some(_) => ClauseCarrier::Structural(record),
                        None => {
                            return Err(identity("Identity carrier has no structural declaration"));
                        }
                    }
                }
                ValueType::Scalar(scalar, _) => ClauseCarrier::Scalar(scalar),
            };
            let position =
                u32::try_from(values.len()).map_err(|_| identity("clause term table overflow"))?;
            // An operation of a const record parameter is the same function
            // wherever a clause applies it, so its record keeps it once for
            // the Identity table of a generic check form.
            if let ClauseOperand::Application {
                declaration,
                arguments,
            } = &operand
                && let ClauseDeclaration::Source {
                    supplier: Some((index, generation)),
                    ..
                } = *declaration
                && let Some(binding) = self
                    .static_contracts
                    .record_binding_mut(symbols::SymbolHandle::from_parts(index, generation))
            {
                let applied = terminal_check_tables::mathematics::IdentityOperation {
                    declaration: *declaration,
                    domains: arguments
                        .iter()
                        .filter_map(|&argument| values.get(argument as usize))
                        .map(|argument| argument.carrier)
                        .collect(),
                    result: carrier,
                };
                if !binding.account.applied.contains(&applied) {
                    binding.account.applied.push(applied);
                }
            }
            values.push(ClauseValue { carrier, operand });
            if reading_scalar {
                let term = crate::body::scalar_clause_value(inferred).ok_or_else(|| {
                    unavailable("clause application needs a scalar result and operands")
                })?;
                return Ok(ClauseTerm::Scalar(term, expected));
            }
            return Ok(ClauseTerm::Operand(position));
        }
        if let ExpressionNode::Member(member) = table.expression(expression)
            && matches!(usage, ClauseUse::Value(_))
        {
            // An admitted storage projection was read at its own place above.
            // A formal or result reaching this path has no constructed fields to unpack.
            if let ExpressionNode::Name(path) = table.expression(member.receiver)
                && (path.reserved_result_of.is_valid()
                    || path
                        .resolved_symbol()
                        .is_some_and(|symbol| scope.slots.iter().any(|slot| slot.symbol == symbol)))
            {
                if path.reserved_result_of.is_valid() {
                    self.require_result_owner(id, scope, path.reserved_result_of)?;
                }
                return Err(unavailable("clause that projects a formal or result"));
            }
            let receiver = self.clause_term(id, scope, member.receiver, ClauseUse::Value(None))?;
            let ClauseTerm::Constructed(ValueType::Record(record, _, _), mut fields) = receiver
            else {
                return Err(violation("projected call did not return a record"));
            };
            let position = self
                .source(id, record)?
                .fields
                .iter()
                .position(|declared| *declared == member.selection.field_symbol())
                .ok_or_else(|| violation("projection names a field outside the called result"))?;
            let selected = fields.swap_remove(position);
            // Selecting one field still forms its siblings, including fields
            // of a nested record whose values the caller will never read.
            while let Some(other) = fields.pop() {
                match other {
                    ClauseTerm::Constructed(_, children) => fields.extend(children),
                    ClauseTerm::Scalar(value, _) => self.retain_term_formation(id, [value])?,
                    _ => return Err(identity("record contains an unformed clause field")),
                }
            }
            return Ok(selected);
        }
        if let ExpressionNode::Indexed(indexed) = table.expression(expression)
            && matches!(usage, ClauseUse::Value(_))
        {
            if let Some(element) = self.unpack_untyped_array_index(id, scope, expression, None)? {
                return self.clause_term(id, scope, element, usage);
            }
            // An admitted storage index was read at its own place above.
            // A formal or result reaching this path has no constructed elements to unpack.
            if let ExpressionNode::Name(path) = table.expression(indexed.collection)
                && (path.reserved_result_of.is_valid()
                    || path
                        .resolved_symbol()
                        .is_some_and(|symbol| scope.slots.iter().any(|slot| slot.symbol == symbol)))
            {
                if path.reserved_result_of.is_valid() {
                    self.require_result_owner(id, scope, path.reserved_result_of)?;
                }
                return Err(unavailable("clause that projects a formal or result"));
            }
            let count = ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .expect("u64 is a carrier"),
            );
            let (_, index_type) = self
                .clause_term(id, scope, indexed.index, ClauseUse::Scalar(Some(count)))?
                .scalar(id)?;
            Self::require_plain_fixed_integer_index(
                id,
                SourceOrigin::of(table.source_span(indexed.index)),
                index_type,
            )?;
            let position = self
                .typed
                .closed_integer_expression_value_in(indexed.index, scope.owner)
                .ok_or_else(|| unavailable("array value index that is not closed"))?;
            // Index directly into `zero_value::<[T; N]>()` in O(1) without materializing
            // every element, while keeping exact bounds and zero-establishment checks.
            if let ExpressionNode::ZeroValue(zero_type) = table.expression(indexed.collection) {
                let array_origin = SourceOrigin::of(table.source_span(indexed.collection));
                let array_type = self.value_type(id, *zero_type)?;
                self.zero_established(id, array_type, None, array_origin)?;
                if !array_type.qualification().domains.is_empty() {
                    return Err(reject(
                        id,
                        array_origin,
                        "zero-established value in a domain that must be established",
                    ));
                }
                let ValueType::Record(record, _, regions) = array_type else {
                    return Err(violation("index of something that is not an array"));
                };
                let (element, qualification, length) = match self.data_type(id, record)?.shape {
                    StorageShape::FixedArray {
                        element,
                        qualification,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    } => (element, qualification, length),
                    StorageShape::FixedArray { .. } => {
                        return Err(unavailable(
                            "zero array index without a fixed literal extent",
                        ));
                    }
                    _ => {
                        return Err(violation("index of something that is not an array"));
                    }
                };
                if !qualification.domains.is_empty() {
                    return Err(reject(
                        id,
                        array_origin,
                        "zero-established value in a domain that must be established",
                    ));
                }
                if position.to_u64().is_none_or(|index| index >= length) {
                    return Err(reject(
                        id,
                        SourceOrigin::of(table.source_span(indexed.index)),
                        format!(
                            "contract array index {position} is outside its fixed extent {length}"
                        ),
                    ));
                }
                let operands = self.collection_index_operand_types(id, record);
                self.complete_contract_operator(id, scope, expression, operands)?;
                let element_type = crate::read::places::with_regions(
                    self.storage_value_type(id, element, qualification)?,
                    regions,
                );
                return build_zero(self, element_type, array_origin);
            }
            let collection =
                self.clause_term(id, scope, indexed.collection, ClauseUse::Value(None))?;
            let ClauseTerm::Constructed(ValueType::Record(record, _, _), mut elements) = collection
            else {
                return Err(violation("indexed value is not a fixed array"));
            };
            if !matches!(
                self.data_type(id, record)?.shape,
                StorageShape::FixedArray { .. }
            ) {
                return Err(violation("indexed value is not a fixed array"));
            }
            let index = position
                .to_u64()
                .and_then(|index| usize::try_from(index).ok())
                .filter(|&index| index < elements.len())
                .ok_or_else(|| {
                    reject(
                        id,
                        SourceOrigin::of(table.source_span(indexed.index)),
                        format!(
                            "contract array index {position} is outside its fixed extent {}",
                            elements.len()
                        ),
                    )
                })?;
            let operands = self.collection_index_operand_types(id, record);
            self.complete_contract_operator(id, scope, expression, operands)?;
            let selected = elements.swap_remove(index);
            // Selecting one element still forms its siblings, including fields
            // or elements of nested constructed values the caller will never read.
            while let Some(other) = elements.pop() {
                match other {
                    ClauseTerm::Constructed(_, children) => elements.extend(children),
                    ClauseTerm::Scalar(value, _) => self.retain_term_formation(id, [value])?,
                    _ => return Err(identity("array contains an unformed clause element")),
                }
            }
            return Ok(selected);
        }
        if let ExpressionNode::ArrayLiteral(_) = table.expression(expression)
            && matches!(usage, ClauseUse::Value(_))
        {
            let reference = table.constructed_value_type_reference(expression);
            if !reference.is_valid() {
                return Err(unavailable(
                    "array literal in a clause has no fixed array type",
                ));
            }
            let constructed = self.value_type(id, reference)?;
            return self.clause_term(id, scope, expression, ClauseUse::Value(Some(constructed)));
        }
        if let ExpressionNode::ZeroValue(zero_type) = table.expression(expression)
            && matches!(usage, ClauseUse::Value(_))
        {
            let ty = self.value_type(id, *zero_type)?;
            return build_zero(self, ty, origin);
        }
        if let ExpressionNode::StructLiteral(literal) = table.expression(expression)
            && literal.case_symbol.is_none()
            && matches!(usage, ClauseUse::Value(_))
        {
            let application = [
                literal.application_type,
                table.constructed_value_type_reference(expression),
            ]
            .into_iter()
            .find(|reference| reference.is_valid());
            let constructed = match application {
                Some(reference) => self.value_type(id, reference)?,
                None => self.record(id, literal.type_symbol)?,
            };
            if !matches!(constructed, ValueType::Record(..)) {
                return Err(identity("clause record literal of a scalar type"));
            }
            return self.clause_term(id, scope, expression, ClauseUse::Value(Some(constructed)));
        }
        let ExpressionNode::Call(call) = table.expression(expression) else {
            return Err(match usage {
                ClauseUse::Proposition => identity("clause application lost its selected call"),
                ClauseUse::Value(_)
                    if !matches!(
                        table.expression(expression),
                        ExpressionNode::StructLiteral(_)
                            | ExpressionNode::Match(_)
                            | ExpressionNode::Name(_)
                    ) =>
                {
                    violation("clause expression does not denote a constructed value")
                }
                _ => unavailable("clause application lost its selected call"),
            });
        };
        let source = table.source_span(expression);
        let unfolded = self.unfold(
            id,
            scope,
            source,
            table.expression_handles(call.arguments),
            call,
        )?;
        if !call.target_symbol.is_valid()
            && let Some(occurrence) = call.authored_call_selection
        {
            // The template left this call open; this alternative's read
            // selected it, and the template's occurrence names that choice.
            let owner = typed
                .unique_machine_by_entry_state_symbol(scope.owner)
                .map_or(scope.owner, |(declaration, _)| declaration.symbol);
            self.completed_operators
                .record_call(owner, expression, occurrence, unfolded.machine);
        }
        let unfolded_machine = unfolded.machine;
        let retain_inputs = matches!(usage, ClauseUse::Proposition);
        let term = self.within_clause_call(id, source, unfolded, retain_inputs, |program, callee, body, expected, actual_places| {
            let value = match usage {
                ClauseUse::Proposition => ClauseTerm::Proposition(program.predicate_body(id,callee,body,expected)?),
                ClauseUse::Value(_) => match body {
                    Some(body) => {
                        program.clause_term(id, callee, body, ClauseUse::Value(Some(expected)))?
                    }
                    None => {
                        let mut values = program
                            .with_value_dispatch(
                                id,
                                callee,
                                callee.owner,
                                true,
                                |program, local_scope, expr, _premise| {
                                    program.clause_term(
                                        id,
                                        local_scope,
                                        expr,
                                        ClauseUse::Value(Some(expected)),
                                    )
                                },
                            )?
                            .filter(|values| values.len() == 1)
                            .ok_or_else(|| {
                                unavailable(
                                    "called value machine in a clause is not one expression",
                                )
                            })?;
                        values.pop().expect("single value arm")
                    }
                },
                _ => unreachable!("every other use was read above"),
            };
            let admit_result = matches!(usage, ClauseUse::Value(_))
                && (matches!(value, ClauseTerm::Constructed(..))
                    || expected.qualification() != Qualification::NONE);
            let mut value = value;
            let mut stack = vec![&mut value];
            while let Some(current) = stack.pop() {
                match current {
                    ClauseTerm::Proposition(prop) => {
                        *prop=Self::rebind_clause_proposition(id,prop,actual_places)?;
                    }
                    ClauseTerm::Scalar(term,_) if !actual_places.is_empty() => {
                        *term=terminal_semantics::substitution::substitute_scalar_term_structural_places_with(term,
                            &|place| actual_places.get(place.get() as usize-1));
                    }
                    ClauseTerm::Constructed(_,fields) => stack.extend(fields.iter_mut()),
                    _ => {}
                }
            }
            Ok((value, admit_result))
        })?;
        if retain_inputs && !self.mathematical {
            self.record_realized_definition(id, unfolded_machine)?;
        }
        Ok(term)
    }

    /// Peel nested `Indexed` selections over an untyped `ArrayLiteral` (one
    /// without a retained `constructed_value_type_reference`), checking bounds,
    /// completing each `[]` contract operator, and retaining formation of every
    /// unselected sibling element. Returns `Ok(None)` when the base collection
    /// is not an untyped `ArrayLiteral`.
    fn unpack_untyped_array_index(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        expected_scalar: Option<ScalarType>,
    ) -> Checked<Option<ExpressionHandle>> {
        let table = &self.typed.expression_table;
        let ExpressionNode::Indexed(indexed) = table.expression(expression) else {
            return Ok(None);
        };
        let collection = match table.expression(indexed.collection) {
            ExpressionNode::ArrayLiteral(_)
                if !table
                    .constructed_value_type_reference(indexed.collection)
                    .is_valid() =>
            {
                indexed.collection
            }
            ExpressionNode::Indexed(_) => {
                let Some(inner) =
                    self.unpack_untyped_array_index(id, scope, indexed.collection, None)?
                else {
                    return Ok(None);
                };
                if !matches!(table.expression(inner), ExpressionNode::ArrayLiteral(_))
                    || table.constructed_value_type_reference(inner).is_valid()
                {
                    return Ok(None);
                }
                inner
            }
            _ => return Ok(None),
        };
        let ExpressionNode::ArrayLiteral(elements) = table.expression(collection) else {
            unreachable!("checked above")
        };
        let elements = table.expression_handles(*elements);
        let count = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is a carrier"),
        );
        let (_, index_type) = self
            .clause_term(id, scope, indexed.index, ClauseUse::Scalar(Some(count)))?
            .scalar(id)?;
        Self::require_plain_fixed_integer_index(
            id,
            SourceOrigin::of(table.source_span(indexed.index)),
            index_type,
        )?;
        let position = self
            .typed
            .closed_integer_expression_value_in(indexed.index, scope.owner)
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Contract("array value index that is not closed"),
                )
            })?;
        let selected_index = position
            .to_u64()
            .and_then(|pos| usize::try_from(pos).ok())
            .filter(|&pos| pos < elements.len())
            .ok_or_else(|| {
                reject(
                    id,
                    SourceOrigin::of(table.source_span(indexed.index)),
                    format!(
                        "contract array index {position} is outside its fixed extent {}",
                        elements.len()
                    ),
                )
            })?;
        let operands = [None, self.collection_count_operand_type(id)];
        self.complete_contract_operator(id, scope, expression, operands)?;
        for (index, &sibling) in elements.iter().enumerate() {
            if index != selected_index {
                self.retain_clause_expression_formation(id, scope, sibling, expected_scalar)?;
            }
        }
        Ok(Some(elements[selected_index]))
    }

    /// Requires a contract array or slice index to have plain fixed-width
    /// integer type (`domains.md#operands`).
    pub(in crate::read) fn require_plain_fixed_integer_index(
        id: MachineId,
        origin: SourceOrigin,
        index_type: ValueType,
    ) -> Checked<()> {
        if !matches!(
            index_type,
            ValueType::Scalar(ScalarType::Integer(integer), Qualification::NONE)
                if integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed
        ) {
            return Err(reject(
                id,
                origin,
                "contract array index is not a plain fixed integer",
            ));
        }
        Ok(())
    }

    fn retain_clause_expression_formation(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        expected_scalar: Option<ScalarType>,
    ) -> Checked<()> {
        let table = &self.typed.expression_table;
        if let ExpressionNode::ArrayLiteral(items) = table.expression(expression) {
            for &item in table.expression_handles(*items) {
                self.retain_clause_expression_formation(id, scope, item, expected_scalar)?;
            }
            return Ok(());
        }
        let term = match table.expression(expression) {
            ExpressionNode::StructLiteral(_) | ExpressionNode::ZeroValue(_) => {
                self.clause_term(id, scope, expression, ClauseUse::Value(None))?
            }
            ExpressionNode::Call(_) => {
                self.clause_term(id, scope, expression, ClauseUse::Value(None))?
            }
            ExpressionNode::Member(_) | ExpressionNode::Indexed(_)
                if self.read_projection(id, scope, expression, None)?.is_none() =>
            {
                self.clause_term(id, scope, expression, ClauseUse::Value(None))?
            }
            _ => self.clause_term(id, scope, expression, ClauseUse::Scalar(expected_scalar))?,
        };
        let mut stack = vec![term];
        while let Some(current) = stack.pop() {
            match current {
                ClauseTerm::Constructed(_, children) => stack.extend(children),
                ClauseTerm::Scalar(value, _) => self.retain_term_formation(id, [value])?,
                ClauseTerm::Place(..) => {}
                _ => {
                    return Err(crate::publication::identity(
                        id,
                        "array contains an unformed clause element",
                    ));
                }
            }
        }
        Ok(())
    }

    pub(in crate::read) fn rebind_clause_proposition(
        id: MachineId,
        proposition: &Proposition,
        places: &[(
            semantic_vocabulary::PlaceId,
            Vec<CanonicalStructuralPathSegment>,
        )],
    ) -> Checked<Proposition> {
        if places.is_empty() {
            return Ok(proposition.clone());
        }
        // Renaming formals to actual places can reverse an equality's
        // canonical operand order, so restore it as call substitution does.
        let rebound =
            terminal_semantics::substitution::substitute_proposition_structural_places_with(
                proposition,
                &|place| places.get(place.get() as usize - 1),
            )
            .map_err(|what| refuse_at(id, Unserved::Contract(what)))?;
        crate::canonical::canonical_clause(rebound, id)
    }

    pub(in crate::read) fn predicate_body(
        &mut self,
        id: MachineId,
        callee: &ClauseScope<'_>,
        body: Option<ExpressionHandle>,
        result: ValueType,
    ) -> Checked<Proposition> {
        if result != ValueType::plain(ScalarType::Boolean) {
            let origin = body.map_or(
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                |body| SourceOrigin::of(self.typed.expression_table.source_span(body)),
            );
            return Err(reject(
                id,
                origin,
                "called predicate whose result is not Boolean",
            ));
        }
        match body {
            Some(body) => self.clause(id, callee, body),
            None => self.dispatch_proposition(id, callee, callee.owner),
        }
    }

    /// Check the callee's premises and read a result in its formal scope.
    /// The result reader also reports whether constructing or qualifying the value
    /// requires checking the callee's full body at this application.
    pub(in crate::read) fn within_clause_call<R>(
        &mut self,
        id: MachineId,
        source: source_text::SourceSpan,
        unfolded: crate::read::clause_calls::UnfoldedCall,
        retain_inputs: bool,
        read_result: impl FnOnce(
            &mut Self,
            &ClauseScope<'_>,
            Option<ExpressionHandle>,
            ValueType,
            &[(
                semantic_vocabulary::PlaceId,
                Vec<CanonicalStructuralPathSegment>,
            )],
        ) -> Checked<(R, bool)>,
    ) -> Checked<R> {
        let actual_places = unfolded.actual_places;
        let remap_prop =
            |prop: Proposition| Self::rebind_clause_proposition(id, &prop, &actual_places);
        let remap_term = |term: &ScalarTerm| -> ScalarTerm {
            if actual_places.is_empty() {
                return term.clone();
            }
            terminal_semantics::substitution::substitute_scalar_term_structural_places_with(
                term,
                &|place| actual_places.get(place.get() as usize - 1),
            )
        };
        let remap_calls = |calls: &mut Option<Vec<terminal_check_tables::program::ClauseCall>>,
                           calls_before: usize,
                           premises_before: usize|
         -> Checked<()> {
            if actual_places.is_empty() {
                return Ok(());
            }
            let Some(calls) = calls.as_mut() else {
                return Ok(());
            };
            for emitted in &mut calls[calls_before..] {
                emitted.requirement = remap_prop(emitted.requirement.clone())?;
                for premise in emitted.premises.iter_mut().skip(premises_before) {
                    *premise = remap_prop(premise.clone())?;
                }
            }
            Ok(())
        };
        let admit_closed_callee_for_ensures = !unfolded.ensures.is_empty()
            && self.type_purpose != crate::read::storage_metadata::TypePurpose::StorageDescription
            && unfolded.type_scope.is_empty();
        let unfolded_machine = unfolded.machine;
        let saved_scope = self.scope.clone();
        self.scope.extend(unfolded.type_scope.iter().copied());
        let next_source_scope = self.extended_source_scope(unfolded.type_sources.clone());
        let saved_source_scope = std::mem::replace(&mut self.source_scope, next_source_scope);
        let unfolded_read = self.within_unfolding(
            id,
            crate::read::clause_calls::Unfolding::new(
                unfolded.machine,
                unfolded.bound.len(),
                unfolded.qualifications,
            ),
            |program| {
                if unfolded.body.is_none() {
                    program
                        .unfolding_calls
                        .last_mut()
                        .expect("active unfolding")
                        .closed_arguments = Self::closed_unfolding_arguments(&unfolded.bound);
                }
                let callee = ClauseScope {
                    slots: &unfolded.callee_slots,
                    values: &[],
                    bound: &unfolded.bound,
                    owner: unfolded.machine,
                    result: ResultTerm::Absent("result in a called machine's body"),
                    subject: None,
                    formal_fields: unfolded.formal_fields,
                    logical: None,
                };
                if callee
                    .slots
                    .iter()
                    .any(|slot| slot.value_type.qualification() != Qualification::NONE)
                {
                    let pred_calls_before =
                        program.reading_clause_calls.as_ref().map_or(0, Vec::len);
                    let pred_premises_before = program.enclosing_requires.len();
                    let slot_predicates =
                        program.signature_predicates(id, &callee, &callee, None)?;
                    remap_calls(
                        &mut program.reading_clause_calls,
                        pred_calls_before,
                        pred_premises_before,
                    )?;
                    for (clause, _) in slot_predicates.requires {
                        program.enclosing_requires.push(remap_prop(clause)?);
                    }
                }
                for req_fact in &unfolded.requires {
                    let req_calls_before =
                        program.reading_clause_calls.as_ref().map_or(0, Vec::len);
                    let req_premises_before = program.enclosing_requires.len();
                    let Some((req_prop, _)) =
                        program.contract_clause(id, &callee, req_fact, true)?
                    else {
                        continue;
                    };
                    let req_prop = remap_prop(req_prop)?;
                    remap_calls(
                        &mut program.reading_clause_calls,
                        req_calls_before,
                        req_premises_before,
                    )?;
                    if let Some(calls) = &mut program.reading_clause_calls {
                        calls.push(terminal_check_tables::program::ClauseCall {
                            premises: program.enclosing_requires.clone(),
                            requirement: req_prop.clone(),
                            at_completion: program.clause_at_completion,
                            source: Some(source),
                        });
                    } else if !program.enclosing_requires.contains(&req_prop) {
                        return Err(refuse_at(
                            id,
                            Unserved::Contract(
                                "called machine in a clause has an unproved precondition",
                            ),
                        ));
                    }
                    // Following premises and the callee body may use this
                    // requirement only after its own question was emitted.
                    program.enclosing_requires.push(req_prop);
                }
                for &guard_expr in &unfolded.crash_guards {
                    let guard = program.clause(id, &callee, guard_expr)?;
                    let decided = proof_admission::closed_guard(&guard, &mut Default::default())
                        .ok()
                        .flatten();
                    if decided != Some(false) {
                        return Err(crate::reject(
                            id,
                            crate::SourceOrigin::of(source),
                            format!(
                                "call `{}` has no observation-free, reach-free, crash-free value denotation",
                                program.typed.symbols.display_path(unfolded_machine, "::")
                            ),
                        ));
                    }
                }
                let body_calls_before = program.reading_clause_calls.as_ref().map_or(0, Vec::len);
                let body_premises_before = program.enclosing_requires.len();
                let result = read_result(
                    program,
                    &callee,
                    unfolded.body,
                    unfolded.result,
                    &actual_places,
                )?;
                if !admit_closed_callee_for_ensures && !unfolded.ensures.is_empty() {
                    program.read_unfolded_ensures(
                        id,
                        &callee,
                        unfolded.entry_state,
                        unfolded.result,
                        &unfolded.ensures,
                    )?;
                }
                remap_calls(
                    &mut program.reading_clause_calls,
                    body_calls_before,
                    body_premises_before,
                )?;
                Ok(result)
            },
        );
        self.source_scope = saved_source_scope;
        self.scope = saved_scope;
        let ((term, admit_result), used) = unfolded_read?;
        if admit_result || admit_closed_callee_for_ensures || unfolded.body.is_none() {
            if unfolded.type_scope.is_empty() {
                self.machine(unfolded_machine)?;
            } else {
                // The body owes the result qualification at the same types as the clause call.
                let types = unfolded
                    .type_scope
                    .into_iter()
                    .map(|(_, value)| value)
                    .collect();
                self.application(
                    id,
                    unfolded_machine,
                    crate::read::machine::ApplicationTypes::Machine(types, unfolded.type_sources),
                )?;
            }
        }
        // A scalar term still contains each used argument. Reading a
        // predicate may discard a branch, so all its arguments must form.
        self.retain_term_formation(
            id,
            unfolded
                .bound
                .into_iter()
                .zip(used)
                .filter_map(|(bound, used)| (retain_inputs || !used).then(|| remap_term(&bound.1))),
        )?;
        Ok(term)
    }
}

#[cfg(test)]
mod classification_tests {
    use super::*;
    use crate::source_state::expression::{
        TableBinaryExpression, TableCallExpression, TableCastExpression,
    };
    use numeric_literals::{IntegerLanding, IntegerLiteral, IntegerRadix, LandedIntegerType};
    use numerics::arithmetic::ArithmeticDomain;
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

    #[test]
    fn clause_term_classifies_handoffs_violations_and_unsupported_capabilities() {
        let mut builder = crate::source_symbols::SymbolTableBuilder::new();
        let owner = builder.insert_root(SymbolKind::Root, symbols::SymbolNameRef::Static("check"));
        builder.insert_children(owner, crate::source_symbols::builtin_function_symbols());
        let mut typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let embed_symbol = typed
            .symbols
            .builtin_function_symbol(symbols::BuiltinFunction::IntegerEmbed)
            .expect("embed builtin");
        let old_symbol = typed
            .symbols
            .builtin_function_symbol(symbols::BuiltinFunction::ContentOld)
            .expect("old builtin");

        let id = MachineId::new(1).expect("valid machine id");
        let empty_scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner,
            result: ResultTerm::Absent("result in an entry clause"),
            subject: None,
            formal_fields: false,
            logical: None,
        };

        // ForeignIdentity: invalid expression handle, internal ClauseTerm mismatch,
        // compiler-attached conflicting flag on `embed`, and value cast without `result_type`.
        let corrupted_embed =
            typed
                .expression_table
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    target_symbol: embed_symbol,
                    static_machine_parameter: owner,
                    ..Default::default()
                })));

        let bad_cast = typed
            .expression_table
            .insert(ExpressionNode::Cast(TableCastExpression {
                value: ExpressionHandle::invalid(),
                target_type: Default::default(),
                operand_type: Default::default(),
                recast_storage_type: Default::default(),
                result_type: Default::default(),
                target_label: Default::default(),
                domain: ArithmeticDomain::Exact,
                semantic_domain: Default::default(),
                semantic_domain_arguments: Default::default(),
                semantic_domain_symbol: SymbolHandle::invalid(),
                semantic_domain_id: Default::default(),
                form: language_core::cast_form::CastForm::Value,
            }));

        // Violation: wrong-arity `embed`, `embed` used where a carrier scalar is expected,
        // typed literal and division in mathematical integer terms, and non-Boolean predicate.
        let bad_arity_embed =
            typed
                .expression_table
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    target_symbol: embed_symbol,
                    ..Default::default()
                })));

        let typed_literal = typed.expression_table.insert(ExpressionNode::Integer(
            IntegerLiteral::from_value(7).with_landing(IntegerLanding {
                landed_type: LandedIntegerType::U64,
                domain: ArithmeticDomain::Exact,
            }),
        ));

        let zero = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::zero()));
        let math_div =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Divide,
                    policy: ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                    left: typed_literal,
                    right: zero,
                }));

        let old_call =
            typed
                .expression_table
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    target_symbol: old_symbol,
                    ..Default::default()
                })));

        // Retained Unsupported: mathematical literal exceeding 128 bits.
        let huge_literal = typed.expression_table.insert(ExpressionNode::Integer(
            IntegerLiteral::from_parts(
                false,
                IntegerRadix::Decimal,
                "340282366920938463463374607431768211456",
            )
            .expect("valid huge literal"),
        ));

        let mut program = Program::new(&typed, false);

        assert_eq!(
            program
                .clause_term(
                    id,
                    &empty_scope,
                    ExpressionHandle::invalid(),
                    ClauseUse::Integer
                )
                .err()
                .expect("invalid handle")
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            ClauseTerm::Operand(0)
                .integer(id)
                .expect_err("non-integer")
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            ClauseTerm::Operand(0)
                .type_body(id)
                .expect_err("non-type")
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .clause_term(id, &empty_scope, corrupted_embed, ClauseUse::Integer)
                .err()
                .expect("corrupted embed")
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .clause_term(id, &empty_scope, bad_cast, ClauseUse::Scalar(None))
                .err()
                .expect("missing cast result_type")
                .reason,
            ForeignIdentity
        );

        assert_eq!(
            ClauseTerm::Operand(0)
                .scalar(id)
                .expect_err("non-scalar")
                .reason,
            Violation
        );
        assert_eq!(
            ClauseTerm::TypeParameter(0)
                .operand(id)
                .expect_err("non-operand")
                .reason,
            Violation
        );
        assert_eq!(
            program
                .clause_term(id, &empty_scope, bad_arity_embed, ClauseUse::Integer)
                .err()
                .expect("wrong-arity embed")
                .reason,
            Violation
        );
        assert_eq!(
            program
                .clause_term(id, &empty_scope, bad_arity_embed, ClauseUse::Scalar(None))
                .err()
                .expect("embed as carrier")
                .reason,
            Violation
        );
        assert_eq!(
            program
                .clause_term(id, &empty_scope, typed_literal, ClauseUse::Integer)
                .err()
                .expect("typed literal in math")
                .reason,
            Violation
        );
        assert_eq!(
            program
                .clause_term(id, &empty_scope, math_div, ClauseUse::Integer)
                .err()
                .expect("division in math")
                .reason,
            Violation
        );
        assert_eq!(
            program
                .clause_term(id, &empty_scope, old_call, ClauseUse::Scalar(None))
                .err()
                .expect("old without argument")
                .reason,
            Violation
        );
        assert_eq!(
            program
                .predicate_body(
                    id,
                    &empty_scope,
                    None,
                    ValueType::plain(ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Signed,
                            32,
                        )
                        .expect("i32"),
                    )),
                )
                .expect_err("non-boolean predicate")
                .reason,
            Violation
        );

        assert_eq!(
            program
                .clause_term(id, &empty_scope, huge_literal, ClauseUse::Integer)
                .err()
                .expect("huge literal")
                .reason,
            Unsupported
        );
    }

    #[test]
    fn clause_term_classifies_scalar_recast_trapping_and_result_violations() {
        use crate::source_state::expression::{
            TableAtomicExpression, TableBorrowExpression, TableNamePath, TableRangeExpression,
            TableSavedSubject,
        };
        use crate::source_state::name::Identifier;
        use language_core::atomic::{
            AtomicExpressionResultCustody, AtomicOrderingPlan, MemoryOrdering,
        };
        use semantic_vocabulary::{IntegerSign, IntegerType};

        let mut builder = crate::source_symbols::SymbolTableBuilder::new();
        let owner = builder.insert_root(SymbolKind::Root, symbols::SymbolNameRef::Static("check"));
        let children: Vec<_> = builder
            .insert_children(
                owner,
                crate::source_symbols::builtin_type_symbols()
                    .into_iter()
                    .chain([
                        (SymbolKind::Parameter, symbols::SymbolNameRef::Static("x")),
                        (
                            SymbolKind::Domain,
                            symbols::SymbolNameRef::Static("Positive"),
                        ),
                    ]),
            )
            .handles()
            .collect();
        let param = children[symbols::BUILTIN_TYPE_COUNT];
        let domain_symbol = children[symbols::BUILTIN_TYPE_COUNT + 1];
        let mut typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let i32_symbol = typed
            .symbols
            .builtin_atom_symbol(symbols::BuiltinTypeAtom::Integer(
                numerics::integer_carrier::FixedInteger::signed(32),
            ))
            .expect("i32 symbol");
        let i32_type = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let trapping_i32 = ValueType::Scalar(
            i32_type,
            Qualification::of_policy(crate::body::Policy::Trapping),
        );
        let id = MachineId::new(1).expect("valid machine id");
        let val_id = ValueId::new(1).expect("valid value id");

        let mut x_members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut x_members, Identifier::generated("x"));
        let x_name = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: x_members,
                symbol: param,
                ..Default::default()
            }));
        let one = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
        let trapping_add =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Add,
                    policy: ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                    left: x_name,
                    right: one,
                }));
        let recast = typed
            .expression_table
            .insert(ExpressionNode::Cast(TableCastExpression {
                value: x_name,
                target_type: Default::default(),
                operand_type: Default::default(),
                recast_storage_type: Default::default(),
                result_type: Default::default(),
                target_label: Default::default(),
                domain: ArithmeticDomain::Exact,
                semantic_domain: Default::default(),
                semantic_domain_arguments: Default::default(),
                semantic_domain_symbol: SymbolHandle::invalid(),
                semantic_domain_id: Default::default(),
                form: language_core::cast_form::CastForm::Recast(
                    language_core::ReferenceAccess::Shared,
                ),
            }));
        let atomic = typed
            .expression_table
            .insert(ExpressionNode::Atomic(TableAtomicExpression {
                value: x_name,
                exchange_operands: None,
                result: ExpressionHandle::invalid(),
                ordering: AtomicOrderingPlan::Store(MemoryOrdering::Publish),
                result_custody: AtomicExpressionResultCustody::Scalar,
            }));
        let range = typed
            .expression_table
            .insert(ExpressionNode::Range(TableRangeExpression {
                start: one,
                end: one,
                end_inclusive: false,
            }));
        let borrow = typed
            .expression_table
            .insert(ExpressionNode::Borrow(TableBorrowExpression {
                target: x_name,
                access: language_core::ReferenceAccess::Shared,
            }));
        let saved = typed
            .expression_table
            .insert(ExpressionNode::SavedSubject(TableSavedSubject::default()));
        let mut result_members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut result_members, Identifier::generated("result"));
        let reserved_result = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: result_members,
                reserved_result_of: owner,
                ..Default::default()
            }));

        // Constrained i32 type adding a declared domain for `scalar_domain_cast_type`.
        let i32_ref = typed.type_reference_table.insert(
            crate::source_state::types::TypeReferenceNode::Named {
                name: Identifier::generated("i32"),
                symbol: i32_symbol,
            },
        );
        let domain_id = typed.semantic_domains.intern("Positive");
        let constraint = typed.type_reference_table.insert_constraints([
            crate::source_state::types::TypeConstraintNode::Domain(
                crate::source_state::types::DomainConstraint {
                    symbol: domain_symbol,
                    semantic_id: domain_id,
                    name: Identifier::generated("Positive"),
                    ..Default::default()
                },
            ),
        ]);
        let positive_i32_ref = typed.type_reference_table.insert(
            crate::source_state::types::TypeReferenceNode::Constrained {
                base_type: i32_ref,
                constraints: constraint,
            },
        );
        typed.push_domain_definition(crate::source_state::domain::DomainDefinition {
            symbol: domain_symbol,
            semantic_id: domain_id,
            name: Identifier::generated("Positive"),
            target_type: i32_ref,
            ..Default::default()
        });

        let slots = [crate::read::Slot {
            symbol: param,
            value_type: trapping_i32,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::default(),
        }];
        let values = [Some(val_id)];
        let absent_scope = ClauseScope {
            slots: &slots,
            values: &values,
            bound: &[],
            owner,
            result: ResultTerm::Absent("result in an entry clause"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let rigid_scope = ClauseScope {
            result: ResultTerm::Unsupported("result of a rigid type"),
            ..absent_scope
        };

        let mut program = Program::new(&typed, false);

        // Violation: trapping-qualified arithmetic, reference recast, atomic, range, borrow,
        // non-constructed scalar in ClauseUse::Value(None), and forbidden `result`.
        for (label, expr, usage) in [
            ("trapping add", trapping_add, ClauseUse::Scalar(None)),
            ("reference recast", recast, ClauseUse::Scalar(None)),
            ("atomic", atomic, ClauseUse::Scalar(None)),
            ("range", range, ClauseUse::Scalar(None)),
            ("borrow", borrow, ClauseUse::Scalar(None)),
            ("scalar in Value(None)", one, ClauseUse::Value(None)),
            ("absent result", reserved_result, ClauseUse::Scalar(None)),
        ] {
            assert_eq!(
                program
                    .clause_term(id, &absent_scope, expr, usage)
                    .err()
                    .unwrap_or_else(|| panic!("{label} should be rejected"))
                    .reason,
                Violation,
                "{label}"
            );
        }

        // ForeignIdentity: unbound SavedSubject and non-Call under ClauseUse::Proposition.
        assert_eq!(
            program
                .clause_term(id, &absent_scope, saved, ClauseUse::Scalar(None))
                .err()
                .expect("unbound saved subject")
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .clause_term(id, &absent_scope, one, ClauseUse::Proposition)
                .err()
                .expect("non-call proposition")
                .reason,
            ForeignIdentity
        );

        // Unsupported: genuinely unserved rigid result stays Unsupported.
        assert_eq!(
            program
                .clause_term(id, &rigid_scope, reserved_result, ClauseUse::Scalar(None))
                .err()
                .expect("rigid result")
                .reason,
            Unsupported
        );

        // Violation: `scalar_domain_cast_type` adding a declared domain in a clause.
        assert_eq!(
            program
                .scalar_domain_cast_type(
                    id,
                    positive_i32_ref,
                    ValueType::plain(i32_type),
                    SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                )
                .expect_err("domain establishment in clause")
                .reason,
            Violation
        );

        // Violation: non-record expressions under `ClauseUse::Value(Some(record))`.
        let record_ty = ValueType::record(semantic_vocabulary::StructuralTypeId::new(1).unwrap());
        for (label, expr) in [
            ("integer for record", one),
            ("binary for record", trapping_add),
            ("borrow for record", borrow),
            ("range for record", range),
            ("atomic for record", atomic),
        ] {
            assert_eq!(
                program
                    .clause_term(id, &absent_scope, expr, ClauseUse::Value(Some(record_ty)))
                    .err()
                    .unwrap_or_else(|| panic!("{label} should reject"))
                    .reason,
                Violation,
                "{label}"
            );
        }
    }
}
