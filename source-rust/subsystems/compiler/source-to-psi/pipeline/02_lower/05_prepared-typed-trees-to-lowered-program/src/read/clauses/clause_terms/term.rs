use super::*;
use crate::StorageShape;
use semantic_vocabulary::ValueId;

impl Program<'_> {
    /// Check the same builtin application in contracts and proof bodies.
    pub(in crate::read) fn embedded_operand(
        &self,
        id: MachineId,
        origin: SourceOrigin,
        call: &crate::source_state::expression::TableCallExpression,
    ) -> Checked<ExpressionHandle> {
        let table = &self.typed.expression_table;
        let identity = |what| crate::publication::identity(id, what);
        let violation = |what: &str| reject(id, origin, what);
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
            || call
                .operational_acknowledgement
                .has_waiting_acknowledgement()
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
        Ok(*argument)
    }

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
        if matches!(usage, ClauseUse::NaturalEquation(_))
            || (matches!(usage, ClauseUse::Natural)
                && matches!(table.expression(expression), ExpressionNode::Call(_)))
        {
            use language_core::core_vocabulary::CoreVocabulary;
            let unsupported = || {
                refuse_at(
                    id,
                    Unserved::Contract("natural equation outside core addition and multiplication"),
                )
            };
            return match table.expression(expression) {
                ExpressionNode::Name(path)
                    if !path.static_application.is_valid()
                        && !path.reserved_result_of.is_valid()
                        && table.name_path_members(path.members).len() == 1 =>
                {
                    let ClauseUse::NaturalEquation(inputs) = usage else {
                        return Err(unsupported());
                    };
                    let (_, term, used) = inputs
                        .iter_mut()
                        .find(|(symbol, _, _)| *symbol == path.symbol)
                        .ok_or_else(unsupported)?;
                    *used = true;
                    Ok(ClauseTerm::Integer(term.clone()))
                }
                ExpressionNode::Call(call)
                    if !call.receiver.is_valid()
                        && call.evidence_arguments.is_empty()
                        && !call
                            .operational_acknowledgement
                            .has_waiting_acknowledgement()
                        && call.runtime_call.is_none()
                        && !call.requirement_application.is_valid()
                        && !call.exact_coercion_target.is_valid()
                        && !call.build_selection.is_valid()
                        && !call.static_machine_parameter.is_valid()
                        && call.static_requirement_dispatch.is_none()
                        && call.quotient_operation.is_none()
                        && call.private_layout_operation.is_none()
                        && call.installed_interrupt_operation.is_none()
                        && call.layout_query.is_none()
                        && call.native_code_layout.is_none() =>
                {
                    self.direct_selection(
                        id,
                        call.target_symbol,
                        call.authored_call_selection,
                        call.authored_call_binding,
                    )?;
                    self.applies_nothing(
                        id,
                        call.target_symbol,
                        call.authored_machine_application,
                        &call.machine_arguments,
                    )?;
                    let machine = self.called_machine(call).ok_or_else(unsupported)?;
                    let vocabulary = self.typed.core_vocabulary(machine.symbol);
                    let arguments = table.expression_handles(call.arguments);
                    if matches!(usage, ClauseUse::Natural) {
                        // The bundled projections are definitions over exact unsigned
                        // carriers. Keep the complete operand for formation checking.
                        let bits = match vocabulary {
                            Some(CoreVocabulary::NaturalFromU64) => Some(64),
                            Some(CoreVocabulary::NaturalFromU128) => Some(128),
                            Some(CoreVocabulary::NaturalOne) if arguments.is_empty() => {
                                let one =
                                    IntegerMathLiteral::new(false, 1).map_err(|_| unsupported())?;
                                return Ok(ClauseTerm::Integer(IntegerMathTerm::IntegerLiteral(
                                    one,
                                )));
                            }
                            _ => None,
                        };
                        if let Some(bits) = bits {
                            let [argument] = arguments else {
                                return Err(unsupported());
                            };
                            let integer = semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                bits,
                            )
                            .map_err(|_| unsupported())?;
                            let scalar = ScalarType::Integer(integer);
                            let (term, actual) = self
                                .clause_term(id, scope, *argument, ClauseUse::Scalar(Some(scalar)))?
                                .scalar(id)?;
                            if actual != ValueType::plain(scalar) || term.scalar_type() != scalar {
                                return Err(violation(
                                    "natural projection changed its source carrier",
                                ));
                            }
                            return Ok(ClauseTerm::Integer(
                                IntegerMathTerm::embed(term).ok_or_else(unsupported)?,
                            ));
                        }
                    }
                    let operation = match vocabulary {
                        Some(CoreVocabulary::NaturalAddition) => IntegerMathTerm::Add,
                        Some(CoreVocabulary::NaturalMultiplication) => IntegerMathTerm::Multiply,
                        _ => return Err(unsupported()),
                    };
                    let [left, right] = arguments else {
                        return Err(unsupported());
                    };
                    let mut operand = |expression| {
                        let child = match &mut usage {
                            ClauseUse::NaturalEquation(inputs) => {
                                ClauseUse::NaturalEquation(inputs)
                            }
                            _ => ClauseUse::Natural,
                        };
                        self.clause_term(id, scope, expression, child)?.integer(id)
                    };
                    Ok(ClauseTerm::Integer(operation(
                        Box::new(operand(*left)?),
                        Box::new(operand(*right)?),
                    )))
                }
                _ => Err(unsupported()),
            };
        }
        if matches!(usage, ClauseUse::Proposition)
            && let ExpressionNode::Call(call) = table.expression(expression)
        {
            use language_core::sealed_intrinsics::{CompilerPrimitive, SealedIntrinsic};
            let target = self
                .entered_machine(call.target_symbol)
                .unwrap_or(call.target_symbol);
            if let Some(SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuSupports(
                architecture,
            ))) = typed.sealed_callable(target)
            {
                let feature = self.read_cpu_feature(
                    id,
                    target,
                    architecture,
                    table.expression_handles(call.arguments),
                    origin,
                )?;
                return Ok(ClauseTerm::Proposition(
                    match self.shared.folded_cpu_support(feature) {
                        Some(true) => Proposition::Truth,
                        Some(false) => Proposition::Falsehood,
                        None => Proposition::CpuSupports(feature),
                    },
                ));
            }
        }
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

        if matches!(usage, ClauseUse::Natural) {
            let ExpressionNode::Cast(cast) = table.expression(expression) else {
                return Err(unavailable(
                    "natural identity without an exact integer conversion",
                ));
            };
            if !self.exact_natural_cast(cast) {
                return Err(violation("expected an exact conversion to core Nat"));
            }
            let term = self
                .clause_term(id, scope, cast.value, ClauseUse::Integer)?
                .integer(id)?;
            Self::check_natural_formation(id, &term)?;
            return Ok(ClauseTerm::Integer(term));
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
                    let argument = self.embedded_operand(id, origin, call)?;
                    // Embedding reads an integer's value without invoking a
                    // carrier operator. Domain qualifications do not change
                    // that value. The checker still proves the operand forms.
                    let (term, value_type) = self
                        .clause_term(id, scope, argument, ClauseUse::Scalar(None))?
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
                        || call
                            .operational_acknowledgement
                            .has_waiting_acknowledgement()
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
                    let address = self.scope_address_context(scope).carrier(id)?;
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
                            let extent_value = match length {
                                terminal_psi::ArrayExtent::Literal(length) => {
                                    Ok(ScalarTerm::Integer {
                                        scalar_type,
                                        value: semantic_vocabulary::IntegerValue::Unsigned(
                                            length.into(),
                                        ),
                                    })
                                }
                                terminal_psi::ArrayExtent::Parameter { owner, value } => {
                                    let binding = self.extent_input(id, owner, value)?;
                                    let ScalarType::Integer(input_type) = binding.scalar_type
                                    else {
                                        return Err(identity(
                                            "fixed-array length input is not an integer",
                                        ));
                                    };
                                    Err((
                                        input_type,
                                        ScalarTerm::Value {
                                            id: value,
                                            scalar_type: binding.scalar_type,
                                        },
                                    ))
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
                                    Err((
                                        input_type,
                                        ScalarTerm::Application {
                                            application,
                                            scalar_type: input_scalar,
                                        },
                                    ))
                                }
                            };
                            match extent_value {
                                Ok(term) => term,
                                Err((input_type, term)) if input_type == scalar_type => term,
                                Err((input_type, term)) => {
                                    ScalarTerm::integer_widen(input_type, scalar_type, term)
                                        .map_err(|_| {
                                            unavailable(
                                                "fixed-array length has no count conversion",
                                            )
                                        })?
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
                                return Err(violation(
                                    "callable field cannot be used as a scalar clause term",
                                ));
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
                                return Err(violation(
                                    "callable field cannot be used as a scalar clause term",
                                ));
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
                        let format = match (source, target) {
                            (
                                ValueType::Scalar(
                                    ScalarType::IeeeFloat(format),
                                    Qualification::NONE,
                                ),
                                ValueType::Scalar(
                                    ScalarType::Integer(integer),
                                    Qualification::NONE,
                                ),
                            ) if integer == format.bits_type() => format,
                            _ => {
                                return Err(unavailable(
                                    "a clause reads a representation view other than a float's unsigned bits",
                                ));
                            }
                        };
                        let term = ScalarTerm::ieee_float_bits(format, operand)
                            .map_err(|_| identity("a float bits view reads another format"))?;
                        (term, target)
                    }
                    ExpressionNode::Unary(unary)
                        if unary.operator == UnaryOperator::Dereference =>
                    {
                        let path = match table.expression(unary.operand) {
                            ExpressionNode::Name(path)
                                if !path.reserved_result_of.is_valid()
                                    && !path.static_application.is_valid() =>
                            {
                                path
                            }
                            _ => {
                                return Err(unavailable(
                                    "dereference of other than a borrowed formal in a clause",
                                ));
                            }
                        };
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
                                return Err(violation(
                                    "callable field cannot be used as a scalar clause term",
                                ));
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
                        // A borrowed scalar named bare is the reference, not
                        // the value it refers to. expressions.md, "Explicit
                        // dereference": "Omega never inserts a dereference to
                        // satisfy an expected value type", operator operands
                        // included, so a clause reads it as a body does.
                        if scope.slots[slot].borrowed.is_some() {
                            return Err(crate::read::rejections::implicit_dereference(
                                id,
                                SourceOrigin::of(table.source_span(read)),
                                scalar_type,
                            ));
                        }
                        if matches!(scalar_type, ScalarType::Callable(_)) {
                            return Err(violation(
                                "callable value cannot be used as a scalar clause term",
                            ));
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
                        return Err(violation(
                            "case test is a proposition and cannot be used as a scalar value",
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
                            violation("short-circuit expression is not a scalar arithmetic term")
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
                        match cast.form {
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
                            language_core::cast_form::CastForm::Entry(_) => {}
                        };
                        let run = self.read_domain_cast(
                            id,
                            crate::read::casts::CastContext::Clause,
                            read,
                            origin,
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
        if let Some((expected, values)) = operands {
            let (position, expected) = self.read_clause_operand(
                id,
                scope,
                expression,
                expected,
                values,
                origin,
                abstract_application,
                substituted_sibling,
            )?;
            if reading_scalar {
                let expected = expected.ok_or_else(|| identity("clause operand lost its type"))?;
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
            self.reject_unprojected_formal_or_result(id, scope, member.receiver)?;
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
            self.reject_unprojected_formal_or_result(id, scope, indexed.collection)?;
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
}

#[cfg(test)]
mod classification_tests;
mod helpers;
mod operands;
