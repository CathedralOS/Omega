// Lowers scalar expressions into Terminal Psi operations in evaluation order,
// minting `OperationSafety` and `CrashCoverage` obligations for partial and
// trapping operations while delegating record-typed expressions to `places`.

use crate::body::Qualification;
use semantic_vocabulary::{ObligationId, OperationId, ScalarType, ValueId};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{Checked, Construct, ProgramPoint, Refusal, RefusalReason};
use terminal_psi::{Operation, OperationKind, OperationResult};

use super::places::{Bound, Witness};
use super::{Evaluation, Lowering, Reached, Value, declaration};
use crate::body::{Expression, ExpressionKind, Policy, Strict, ValueType};
use crate::{SourceOrigin, Unserved, refuse};

// Synthetic operations inherit the closest authored expression. A nested
// operand may already have identified a more precise site.
fn expression_refusal(source: SourceOrigin, mut failure: Refusal) -> Refusal {
    if failure.reason == RefusalReason::ForeignIdentity && failure.source_span.is_none() {
        failure.source_span = source.span();
    }
    failure
}

impl Lowering<'_> {
    pub(super) fn operation_identity(&mut self, source: SourceOrigin) -> OperationId {
        let id = self.sources.operations.push(source.into());
        let location = self.operation_locations.push(None);
        debug_assert_eq!(id, location);
        id
    }

    /// Creates an `OperationSafety` check for `operation` at the current point.
    pub(super) fn safety(
        &mut self,
        operation: OperationId,
        source: SourceOrigin,
    ) -> Checked<ObligationId> {
        let before = self.here()?;
        Ok(self.obligation(
            ObligationKind::OperationSafety {
                site: terminal_check_tables::obligations::ExecutionSite::Operation(operation),
            },
            before,
            source,
        ))
    }

    pub(super) fn emit(
        &mut self,
        operation: OperationId,
        result: Option<ScalarType>,
        kind: OperationKind,
    ) -> Checked<Value> {
        let (result, value) = match result {
            Some(scalar_type) => {
                let value = self.value(scalar_type, ValueOrigin::Operation(operation));
                (
                    OperationResult::Scalar(declaration(value, scalar_type)),
                    Value::Scalar(value),
                )
            }
            None => (OperationResult::Unit, Value::Unit),
        };
        self.emit_operation(operation, result, kind)?;
        Ok(value)
    }

    pub(super) fn emit_operation(
        &mut self,
        operation: OperationId,
        result: OperationResult,
        kind: OperationKind,
    ) -> Checked<()> {
        let block = self.current()?;
        let before = self.here()?;
        let runtime_indices: Vec<ObligationId> = kind
            .structural_projections()
            .into_iter()
            .flat_map(|projection| projection.path.iter())
            .filter_map(|segment| match segment {
                terminal_psi::StructuralPathSegment::RuntimeIndex { obligation, .. } => {
                    Some(*obligation)
                }
                _ => None,
            })
            .collect();
        for obligation in runtime_indices {
            self.reanchor_runtime_index_obligation(obligation, before)?;
        }
        let ordinal = self.draft()?.operations.len();
        let location = self.operation_locations.get_mut(operation).ok_or_else(|| {
            terminal_check_tables::Refusal {
                reason: terminal_check_tables::RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(
                    self.id,
                    Construct::Operation(operation),
                ),
                source_span: None,
                detail: Box::from("an operation has no allocated source coordinate"),
                obligation: None,
            }
        })?;
        if location.replace((block, ordinal)).is_some() {
            return Err(self.internal("an operation was emitted twice"));
        }
        self.draft()?
            .operations
            .push(Operation::unsuspended(operation, result, kind));
        self.point = Some(ProgramPoint::AfterOperation(operation));
        Ok(())
    }

    /// Builds an integer literal wider than `i128`/`u128` using exact base-2^126
    /// multiply, add, and (for negative values) subtraction.
    ///
    /// Every wide literal here requires an integer carrier that admits `2^126`
    /// (unbounded `i`/`u` or fixed-width `>= 129` bits, since `<= 128`-bit
    /// values take the compact path above). Representing negative `v` via
    /// `positive = -v - 1` keeps every intermediate inside `[0, max]` even for
    /// `i<N>::MIN = -2^(N-1)`, and using exact arithmetic lets the proof kernel
    /// fold wide literals back to their mathematical integer values.
    fn emit_wide_integer(
        &mut self,
        value: &bignum::BigInt,
        result: Option<ScalarType>,
        source: SourceOrigin,
    ) -> Checked<Value> {
        let Some(scalar @ ScalarType::Integer(integer)) = result else {
            return Err(self.internal("a wide integer literal requires a concrete integer type"));
        };
        if !integer.admits_big(value) {
            return Err(self.internal("a wide integer literal exceeds its declared carrier"));
        }
        if let Some(compact) = integer.compact_literal(value) {
            let operation = self.operation_identity(source);
            return self.emit(
                operation,
                result,
                OperationKind::IntegerConstant { value: compact },
            );
        }
        let make_chunk = |chunk: u128| match integer.sign() {
            semantic_vocabulary::IntegerSign::Unsigned => {
                semantic_vocabulary::IntegerValue::Unsigned(chunk)
            }
            semantic_vocabulary::IntegerSign::Signed => {
                semantic_vocabulary::IntegerValue::Signed(chunk as i128)
            }
        };
        let negative = value.is_negative();
        let positive = if negative {
            // `-(v + 1)` fits in `[0, 2^(N-1) - 1]` for every negative `v`, including `i<N>::MIN`.
            value.negate().sub(&bignum::BigInt::from_u64(1))
        } else {
            value.clone()
        };
        let words = positive.magnitude_words();
        const CHUNK_BITS: usize = 126;
        let chunk_count = positive.bit_length().div_ceil(CHUNK_BITS).max(1);
        let chunk_at = |index: usize| -> u128 {
            let start_bit = index * CHUNK_BITS;
            let mut chunk = 0u128;
            for bit_offset in (0..CHUNK_BITS).step_by(64) {
                let bit = start_bit + bit_offset;
                let word_index = bit / 64;
                let shift = bit % 64;
                let mut piece = if word_index < words.len() {
                    u128::from(words[word_index] >> shift)
                } else {
                    0
                };
                if shift != 0 && word_index + 1 < words.len() {
                    piece |= u128::from(words[word_index + 1]) << (64 - shift);
                }
                let remaining = CHUNK_BITS - bit_offset;
                if remaining < 64 {
                    piece &= (1u128 << remaining) - 1;
                } else {
                    piece &= u128::from(u64::MAX);
                }
                chunk |= piece << bit_offset;
            }
            chunk
        };
        let emit_const = |this: &mut Self, value: semantic_vocabulary::IntegerValue| {
            let operation = this.operation_identity(source);
            match this.emit(
                operation,
                Some(scalar),
                OperationKind::IntegerConstant { value },
            )? {
                Value::Scalar(id) => Ok(id),
                _ => Err(this.internal("wide integer chunk emitted no scalar")),
            }
        };
        let mut accumulated = emit_const(self, make_chunk(chunk_at(chunk_count - 1)))?;
        if chunk_count > 1 {
            let radix = emit_const(self, make_chunk(1u128 << CHUNK_BITS))?;
            for index in (0..chunk_count - 1).rev() {
                let mul_op = self.operation_identity(source);
                let mul_ob = self.safety(mul_op, source)?;
                accumulated = match self.emit(
                    mul_op,
                    Some(scalar),
                    OperationKind::ExactIntegerMultiply {
                        left: accumulated,
                        right: radix,
                        obligation: mul_ob,
                    },
                )? {
                    Value::Scalar(id) => id,
                    _ => return Err(self.internal("wide integer multiply emitted no scalar")),
                };
                let chunk_val = chunk_at(index);
                if chunk_val != 0 {
                    let chunk = emit_const(self, make_chunk(chunk_val))?;
                    let add_op = self.operation_identity(source);
                    let add_ob = self.safety(add_op, source)?;
                    accumulated = match self.emit(
                        add_op,
                        Some(scalar),
                        OperationKind::ExactIntegerAdd {
                            left: accumulated,
                            right: chunk,
                            obligation: add_ob,
                        },
                    )? {
                        Value::Scalar(id) => id,
                        _ => return Err(self.internal("wide integer add emitted no scalar")),
                    };
                }
            }
        }
        if negative {
            let zero = emit_const(self, integer.zero())?;
            let sub_op = self.operation_identity(source);
            let sub_ob = self.safety(sub_op, source)?;
            accumulated = match self.emit(
                sub_op,
                Some(scalar),
                OperationKind::ExactIntegerSubtract {
                    left: zero,
                    right: accumulated,
                    obligation: sub_ob,
                },
            )? {
                Value::Scalar(id) => id,
                _ => return Err(self.internal("wide integer negate emitted no scalar")),
            };
            let one = emit_const(self, make_chunk(1))?;
            let dec_op = self.operation_identity(source);
            let dec_ob = self.safety(dec_op, source)?;
            accumulated = match self.emit(
                dec_op,
                Some(scalar),
                OperationKind::ExactIntegerSubtract {
                    left: accumulated,
                    right: one,
                    obligation: dec_ob,
                },
            )? {
                Value::Scalar(id) => id,
                _ => return Err(self.internal("wide integer decrement emitted no scalar")),
            };
        }
        Ok(Value::Scalar(accumulated))
    }

    pub(super) fn scalar(&mut self, expression: &Expression) -> Evaluation<ValueId> {
        match continuing!(self.expression(expression)) {
            Value::Scalar(value) => Ok(Reached::Value(value)),
            Value::Record(_) => Err(self.internal("a record is used as a scalar value")),
            Value::Unit => Err(self.internal("a Unit call is used as a value")),
        }
    }

    /// Reads an erased expression (literal, scalar slot, or erased slot) as a
    /// proof term without emitting runtime operations (contracts.md).
    pub(super) fn witness(&mut self, expression: &Expression) -> Checked<Witness> {
        match (&expression.kind, expression.result) {
            (
                ExpressionKind::Integer(value),
                Some(ValueType::Scalar(ScalarType::Integer(integer_type), Qualification::NONE)),
            ) => Ok(Witness::Integer(integer_type, *value)),
            (
                ExpressionKind::WideInteger(value),
                Some(ValueType::Scalar(ScalarType::Integer(integer_type), Qualification::NONE)),
            ) => {
                let term = semantic_vocabulary::ScalarTerm::integer_literal(
                    integer_type,
                    (**value).clone(),
                )
                .map_err(|_| self.internal("wide integer witness exceeds its carrier"))?;
                let index = self.erased_applications.len();
                self.erased_applications.push(term);
                Ok(Witness::Application(index))
            }
            (
                ExpressionKind::Float(value),
                Some(ValueType::Scalar(ScalarType::IeeeFloat(_), _)),
            ) => {
                let index = self.erased_applications.len();
                self.erased_applications
                    .push(semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(*value));
                Ok(Witness::Application(index))
            }
            (ExpressionKind::Boolean(value), _) => Ok(Witness::Boolean(*value)),
            (ExpressionKind::Slot(slot), Some(ValueType::Scalar(scalar_type, _))) => {
                match *self.slot_mut(*slot)? {
                    Some(Bound::Scalar(value)) => Ok(Witness::Value(value, scalar_type)),
                    Some(Bound::Erased(witness)) => Ok(witness),
                    Some(Bound::UninitializedRegister) => {
                        Err(self.uninitialized_register(expression.source))
                    }
                    Some(
                        Bound::Home(_)
                        | Bound::Record(_)
                        | Bound::Observed(_)
                        | Bound::ErasedFormal(_)
                        | Bound::ErasedRecord(_),
                    )
                    | None => Err(refuse(
                        self.id,
                        self.current.map_or(Construct::Machine, Construct::Block),
                        Unserved::Expression("erased term that reads storage"),
                    )),
                }
            }
            _ => Err(refuse(
                self.id,
                self.current.map_or(Construct::Machine, Construct::Block),
                Unserved::Expression("erased term other than a literal or a binding"),
            )),
        }
    }

    /// Reads a scalar field of a record parameter as a `ScalarTerm` at the
    /// current version without emitting runtime operations.
    fn field_subject(
        &mut self,
        argument: &Expression,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        formal: ScalarType,
    ) -> Checked<semantic_vocabulary::ScalarTerm> {
        use semantic_vocabulary::{ContentPlaceVersion, ScalarTerm};
        let ExpressionKind::Slot(slot) = argument.kind else {
            return Err(self.internal("logical data subject is not a named record formal"));
        };
        let (Some(Bound::Record(root)) | Some(Bound::Home(root))) = *self.slot_mut(slot)? else {
            return Err(crate::publication::identity(
                self.id,
                "logical data subject that is not a record place",
            ));
        };
        let path = path.to_vec();
        let version = ContentPlaceVersion::Current;
        Ok(match formal {
            ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                version,
                root,
                path,
                scalar_type,
            },
            ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                version,
                root,
                path,
                width,
            },
            ScalarType::IeeeFloat(format) => ScalarTerm::ieee_float_field_path(root, path, format),
            ScalarType::UnsizedBoolean | ScalarType::Callable(_) => {
                return Err(self.internal("logical data subject is not a storable scalar field"));
            }
        })
    }

    /// Returns the root place of a sum parameter.
    fn sum_subject(&mut self, sum: &Expression) -> Checked<semantic_vocabulary::PlaceId> {
        let ExpressionKind::Slot(slot) = sum.kind else {
            return Err(self.internal("logical sum subject is not a named sum formal"));
        };
        let (Some(Bound::Record(root)) | Some(Bound::Home(root))) = *self.slot_mut(slot)? else {
            return Err(crate::publication::identity(
                self.id,
                "logical sum subject that is not a sum place",
            ));
        };
        Ok(root)
    }

    fn theorem_application(
        &mut self,
        theorem: terminal_psi::TheoremSource,
        arguments: &[Expression],
        fields: &[std::sync::Arc<[semantic_vocabulary::CanonicalStructuralPathSegment]>],
        sums: &[Expression],
        instantiation: &[terminal_psi::TheoremSource],
        source: SourceOrigin,
    ) -> Checked<()> {
        let (requires, arguments) = match theorem {
            terminal_psi::TheoremSource::Formal(proof_position) => {
                let parameter = self
                    .signatures
                    .theorems
                    .iter()
                    .find(|parameter| {
                        parameter.machine == self.id && parameter.proof_position == proof_position
                    })
                    .ok_or_else(|| {
                        self.internal("logical application has no declared proof formal")
                    })?;
                if arguments.len() != parameter.contract.parameters.len() {
                    return Err(self.internal("logical application has another subject telescope"));
                }
                let requires = parameter.contract.requires.len();
                let formal_types: Vec<_> = parameter
                    .contract
                    .parameters
                    .iter()
                    .map(|formal| formal.scalar_type)
                    .collect();
                if fields.len() != arguments.len() {
                    return Err(self.internal("logical application lost its subject paths"));
                }
                let arguments = arguments
                    .iter()
                    .zip(formal_types)
                    .zip(fields)
                    .map(|((argument, formal), path)| {
                        let subject = if path.is_empty() {
                            self.witness(argument)?.term(&self.erased_applications)
                        } else {
                            self.field_subject(argument, path, formal)?
                        };
                        if subject.scalar_type() != formal {
                            return Err(
                                self.internal("logical application has another subject carrier")
                            );
                        }
                        Ok(subject)
                    })
                    .collect::<Checked<Vec<_>>>()?;
                if sums.len() != parameter.contract.data_subjects.len() {
                    return Err(self.internal("logical application lost a sum subject"));
                }
                (requires, arguments)
            }
            // A named machine lists scalar parameters before erased parameters
            // in Terminal Psi (`terminal_semantics::theorems::named_contract`).
            terminal_psi::TheoremSource::Named(callee) => {
                let signature = terminal_check_tables::row(
                    self.signatures.machines,
                    callee,
                    self.id,
                    Construct::Machine,
                )?;
                if signature.result.is_some()
                    || !signature.borrowed.is_empty()
                    || arguments.len() != signature.parameters.len()
                {
                    return Err(self.internal("named theorem application has another telescope"));
                }
                let mut scalars = Vec::with_capacity(arguments.len());
                let mut erased = Vec::new();
                for (position, (argument, formal)) in arguments
                    .iter()
                    .zip(signature.parameters.iter())
                    .enumerate()
                {
                    let ValueType::Scalar(formal, _) = formal else {
                        return Err(self.internal("named theorem formal that is no scalar"));
                    };
                    let subject = self.witness(argument)?.term(&self.erased_applications);
                    if subject.scalar_type() != *formal {
                        return Err(
                            self.internal("logical application has another subject carrier")
                        );
                    }
                    if signature.is_erased(position) {
                        erased.push(subject);
                    } else {
                        scalars.push(subject);
                    }
                }
                scalars.extend(erased);
                (signature.requires.len(), scalars)
            }
        };
        let data_arguments = sums
            .iter()
            .map(|sum| self.sum_subject(sum))
            .collect::<Checked<Vec<_>>>()?;
        let successor = self.block(source);
        let edge = self.edge(
            terminal_check_tables::edges::Destination::Block(successor),
            source,
        )?;
        let mut requirements = Vec::with_capacity(requires);
        for clause in 0..requires {
            let clause = self.position(clause)?;
            requirements.push(self.obligation(
                ObligationKind::TheoremRequirement { edge, clause },
                ProgramPoint::Edge(edge),
                source,
            ));
        }
        self.terminate(terminal_psi::Terminator::Jump {
            edge,
            target: successor,
            arguments: terminal_psi::ThinList::new(),
            erased_arguments: terminal_psi::ThinList::new(),
            erased_proof_arguments: terminal_psi::ThinList::new(),
            structural_arguments: terminal_psi::ThinList::new(),
            cleanup_actions: terminal_psi::ThinList::new(),
        })?;
        self.outputs
            .theorem_applications
            .push(terminal_psi::TheoremApplication {
                machine: self.id,
                edge,
                successor,
                source: theorem,
                arguments,
                data_arguments,
                requirements,
                instantiation: instantiation
                    .iter()
                    .map(|source| terminal_psi::TheoremInstantiation {
                        source: *source,
                        derivations: Vec::new(),
                    })
                    .collect(),
            });
        self.enter(successor);
        Ok(())
    }

    pub(super) fn result_type(&self, expression: &Expression) -> Checked<ScalarType> {
        expression
            .result
            .and_then(ValueType::scalar)
            .ok_or_else(|| self.internal("an operand has no scalar type"))
    }

    pub(super) fn expression(&mut self, expression: &Expression) -> Evaluation<Value> {
        self.qualified_expression(expression)
            .map_err(|failure| expression_refusal(expression.source, failure))
    }

    fn qualified_expression(&mut self, expression: &Expression) -> Evaluation<Value> {
        let mut evaluated = self.expression_inner(expression)?;
        if let Reached::Value(Value::Scalar(value)) = evaluated {
            evaluated = Reached::Value(Value::Scalar(
                self.finish_scalar_qualification(expression, value)?,
            ));
        }
        Ok(evaluated)
    }

    fn finish_scalar_qualification(
        &mut self,
        expression: &Expression,
        value: ValueId,
    ) -> Checked<ValueId> {
        if let Some(ValueType::Scalar(carrier, qualification)) = expression.result {
            // Primitive operations compute on raw integer values and establish
            // any result qualification through the ordinary cast check.
            let value = if (!qualification.domains.is_empty() || qualification.policy.is_some())
                && matches!(
                    expression.kind,
                    ExpressionKind::Strict { .. } | ExpressionKind::BitwiseNot(_)
                ) {
                self.qualify(
                    value,
                    Qualification::NONE.with_secrecy(qualification.secrecy),
                )?;
                self.establish_predicates(
                    value,
                    carrier,
                    qualification,
                    &[],
                    &[],
                    None,
                    expression.source,
                )?
            } else {
                value
            };
            self.qualify(value, qualification)?;
            return Ok(value);
        }
        Ok(value)
    }

    fn expression_inner(&mut self, expression: &Expression) -> Evaluation<Value> {
        let source = expression.source;
        // Record expressions produce storage roots; everything below is scalar or Unit.
        let result = match expression.result {
            Some(ValueType::Record(_, _, _)) => {
                return self
                    .record(expression)
                    .map(|reached| reached.map(Value::Record));
            }
            Some(ValueType::Scalar(scalar_type, _)) => Some(scalar_type),
            None => None,
        };
        match &expression.kind {
            ExpressionKind::ScalarSelect {
                condition,
                when_true,
                when_false,
            } => {
                let condition = continuing!(self.scalar(condition));
                let when_true = continuing!(self.scalar(when_true));
                let when_false = continuing!(self.scalar(when_false));
                let operation = self.operation_identity(source);
                self.emit(
                    operation,
                    result,
                    OperationKind::ScalarSelect {
                        condition,
                        when_true,
                        when_false,
                    },
                )
                .map(Reached::Value)
            }
            ExpressionKind::ScalarClassify(operand) => {
                let value = continuing!(self.scalar(operand));
                let operation = self.operation_identity(source);
                self.emit(operation, result, OperationKind::ScalarClassify { value })
                    .map(Reached::Value)
            }
            ExpressionKind::ScalarDeclassify {
                value: operand,
                service,
            } => {
                let value = continuing!(self.scalar(operand));
                let operation = self.operation_identity(source);
                self.emit(
                    operation,
                    result,
                    OperationKind::ScalarDeclassify {
                        value,
                        service: Some(*service),
                    },
                )
                .map(Reached::Value)
            }
            ExpressionKind::ReclassifyStorage(_) => {
                Err(self.internal("a storage reclassification has a scalar type"))
            }
            ExpressionKind::TestMembership {
                subject,
                domain,
                predicate,
            } => {
                continuing!(self.observe_membership(subject, *domain, source));
                self.expression(predicate)
            }
            ExpressionKind::TheoremApplication {
                source: theorem,
                arguments,
                fields,
                sums,
                instantiation,
            } => {
                self.theorem_application(*theorem, arguments, fields, sums, instantiation, source)?;
                Ok(Reached::Value(Value::Unit))
            }
            ExpressionKind::Atomic(operation) => match operation {
                crate::body::AtomicOperation::Access(access) => {
                    self.atomic_access(access, expression.result, source)
                }
                crate::body::AtomicOperation::Fence(ordering) => {
                    let operation = self.operation_identity(source);
                    self.emit(
                        operation,
                        None,
                        OperationKind::AtomicFence {
                            ordering: *ordering,
                        },
                    )
                    .map(Reached::Value)
                }
            },
            ExpressionKind::RegisterAccess {
                operation,
                inputs,
                service,
                ..
            } => {
                use language_core::inline_assembly::AsmRegisterOperation;
                let mut lowered = Vec::with_capacity(inputs.len());
                for input in inputs.iter() {
                    lowered.push(continuing!(self.scalar(input)));
                }
                let event = match (*operation, lowered.as_slice()) {
                    (AsmRegisterOperation::SystemRead(register), []) => {
                        terminal_psi::RegisterAccessEvent::Read { register }
                    }
                    (AsmRegisterOperation::Aarch64ReadDit, []) => {
                        terminal_psi::RegisterAccessEvent::Aarch64ReadDit
                    }
                    (AsmRegisterOperation::PortRead, [port]) => {
                        terminal_psi::RegisterAccessEvent::PortRead { port: *port }
                    }
                    (AsmRegisterOperation::PortRead16, [port]) => {
                        terminal_psi::RegisterAccessEvent::PortRead16 { port: *port }
                    }
                    (AsmRegisterOperation::PortRead32, [port]) => {
                        terminal_psi::RegisterAccessEvent::PortRead32 { port: *port }
                    }
                    (AsmRegisterOperation::ModelSpecificRead, [index]) => {
                        terminal_psi::RegisterAccessEvent::ModelSpecificRead { index: *index }
                    }
                    (AsmRegisterOperation::TimeStampCounterRead, []) => {
                        terminal_psi::RegisterAccessEvent::TimeStampCounterRead
                    }
                    _ => {
                        return Err(self.internal(
                            "expression register access disagrees with its catalog inputs",
                        ));
                    }
                };
                let id = self.operation_identity(source);
                self.emit(
                    id,
                    result,
                    OperationKind::RegisterAccess {
                        service: *service,
                        event,
                    },
                )
                .map(Reached::Value)
            }
            ExpressionKind::DescriptorControl(operation) => {
                use crate::body::DescriptorControlOperation;
                match operation {
                    DescriptorControlOperation::ReadTaskRegister { service, .. } => {
                        let id = self.operation_identity(source);
                        self.emit(
                            id,
                            result,
                            OperationKind::ReadTaskRegister { service: *service },
                        )
                        .map(Reached::Value)
                    }
                    DescriptorControlOperation::ReadSegmentSelector {
                        register, service, ..
                    } => {
                        let id = self.operation_identity(source);
                        self.emit(
                            id,
                            result,
                            OperationKind::ReadSegmentSelector {
                                service: *service,
                                register: *register,
                            },
                        )
                        .map(Reached::Value)
                    }
                    DescriptorControlOperation::ReloadSegmentDescriptors {
                        kind,
                        entries,
                        gdt,
                        selector,
                        scratch,
                        service,
                        ..
                    } => {
                        let gdt_lent = continuing!(self.lend(
                            gdt,
                            language_core::ReferenceAccess::Mutable,
                            true
                        ));
                        let selector = continuing!(self.scalar(selector));
                        let scratch_lent = continuing!(self.lend(
                            scratch,
                            language_core::ReferenceAccess::Mutable,
                            false
                        ));
                        let gdt_place = gdt_lent.place;
                        let scratch_place = scratch_lent.place;
                        let mut temporaries = Vec::new();
                        if let Some(temp) = gdt_lent.temporary {
                            temporaries.push(temp);
                        }
                        if let Some(temp) = scratch_lent.temporary {
                            temporaries.push(temp);
                        }
                        let id = self.operation_identity(source);
                        let site = terminal_check_tables::obligations::ExecutionSite::Operation(id);
                        let arguments = self.structural_arguments(
                            vec![gdt_lent.argument, scratch_lent.argument],
                            site,
                            source,
                        )?;
                        let [gdt_arg, scratch_arg] = arguments.try_into().map_err(|_| {
                            self.internal(
                                "segment reload requires GDT and scratch structural arguments",
                            )
                        })?;
                        let value = self.emit(
                            id,
                            result,
                            OperationKind::ReloadSegmentDescriptors {
                                service: *service,
                                entries: *entries,
                                kind: *kind,
                                gdt: gdt_arg,
                                selector,
                                scratch: scratch_arg,
                            },
                        )?;
                        self.unknown_contents(gdt_place, id)?;
                        self.unknown_contents(scratch_place, id)?;
                        if !temporaries.is_empty() {
                            self.retire_homes(&temporaries, source)?;
                        }
                        Ok(Reached::Value(value))
                    }
                    DescriptorControlOperation::ActivateTaskRegister {
                        entries,
                        gdt,
                        task_state,
                        task_state_access,
                        selector,
                        scratch,
                        service,
                        ..
                    } => {
                        let gdt_lent = continuing!(self.lend(
                            gdt,
                            language_core::ReferenceAccess::Mutable,
                            true
                        ));
                        let task_state_lent =
                            continuing!(self.lend(task_state, *task_state_access, true));
                        let selector = continuing!(self.scalar(selector));
                        let scratch_lent = continuing!(self.lend(
                            scratch,
                            language_core::ReferenceAccess::Mutable,
                            false
                        ));
                        let gdt_place = gdt_lent.place;
                        let scratch_place = scratch_lent.place;
                        let mut temporaries = Vec::new();
                        if let Some(temp) = gdt_lent.temporary {
                            temporaries.push(temp);
                        }
                        if let Some(temp) = task_state_lent.temporary {
                            temporaries.push(temp);
                        }
                        if let Some(temp) = scratch_lent.temporary {
                            temporaries.push(temp);
                        }
                        let id = self.operation_identity(source);
                        let site = terminal_check_tables::obligations::ExecutionSite::Operation(id);
                        let arguments = self.structural_arguments(
                            vec![
                                gdt_lent.argument,
                                task_state_lent.argument,
                                scratch_lent.argument,
                            ],
                            site,
                            source,
                        )?;
                        let [gdt_arg, task_state_arg, scratch_arg] =
                            arguments.try_into().map_err(|_| {
                                self.internal(
                                    "task activation requires GDT, task-state and scratch structural arguments",
                                )
                            })?;
                        let value = self.emit(
                            id,
                            result,
                            OperationKind::ActivateTaskRegister {
                                service: *service,
                                entries: *entries,
                                gdt: gdt_arg,
                                task_state: task_state_arg,
                                selector,
                                scratch: scratch_arg,
                            },
                        )?;
                        self.unknown_contents(gdt_place, id)?;
                        self.unknown_contents(scratch_place, id)?;
                        if !temporaries.is_empty() {
                            self.retire_homes(&temporaries, source)?;
                        }
                        Ok(Reached::Value(value))
                    }
                }
            }
            ExpressionKind::Zero => {
                let scalar = self.result_type(expression)?;
                self.zero(scalar, source)
                    .map(|value| Reached::Value(Value::Scalar(value)))
            }
            ExpressionKind::Integer(value) => {
                let operation = self.operation_identity(source);
                self.emit(
                    operation,
                    result,
                    OperationKind::IntegerConstant { value: *value },
                )
                .map(Reached::Value)
            }
            ExpressionKind::WideInteger(value) => self
                .emit_wide_integer(value, result, source)
                .map(Reached::Value),
            ExpressionKind::Float(value) => {
                let operation = self.operation_identity(source);
                self.emit(
                    operation,
                    result,
                    OperationKind::IeeeFloatConstant { value: *value },
                )
                .map(Reached::Value)
            }
            ExpressionKind::CpuSupports(feature) => {
                let operation = self.operation_identity(source);
                self.emit(
                    operation,
                    result,
                    OperationKind::CpuSupports { feature: *feature },
                )
                .map(Reached::Value)
            }
            ExpressionKind::Boolean(value) => {
                let operation = self.operation_identity(source);
                self.emit(
                    operation,
                    result,
                    OperationKind::BooleanConstant { value: *value },
                )
                .map(Reached::Value)
            }
            ExpressionKind::MachineValue {
                contract,
                descriptor,
            } => {
                if result != Some(ScalarType::Callable(*contract))
                    || !matches!(
                        self.callables.descriptors.get(*descriptor),
                        Some(selection) if selection.contract == *contract
                    )
                {
                    return Err(self.internal("machine construction changes its retained contract"));
                }
                let operation = self.operation_identity(source);
                let value = self.emit(
                    operation,
                    result,
                    OperationKind::SelectMachine {
                        descriptor: *descriptor,
                    },
                )?;
                Ok(Reached::Value(value))
            }
            ExpressionKind::Slot(slot) => {
                let bound = *self.slot_mut(*slot)?;
                match bound {
                    Some(Bound::Scalar(value)) => Ok(Reached::Value(Value::Scalar(value))),
                    Some(Bound::Home(home)) => self.read_home(home, expression).map(Reached::Value),
                    Some(Bound::Observed(index)) => self
                        .read_observed_scalar(index, expression)
                        .map(Reached::Value),
                    Some(Bound::Record(_)) => Err(self.internal("a record slot has a scalar type")),
                    // The reader rejects runtime reads of erased bindings, so this indicates a malformed body.
                    Some(Bound::Erased(_) | Bound::ErasedFormal(_) | Bound::ErasedRecord(_)) => {
                        Err(self.internal("an erased binding is read as a runtime value"))
                    }
                    Some(Bound::UninitializedRegister) => {
                        Err(self.uninitialized_register(expression.source))
                    }
                    None => Err(self.internal("a slot is read before it is bound")),
                }
            }
            ExpressionKind::Index {
                base,
                index,
                contract,
            } => self.read_index(base, index, contract, expression),
            ExpressionKind::NativeBorrow { .. } => {
                Err(self.internal("a native reference requires structural result storage"))
            }
            ExpressionKind::EstablishActivationClaim { .. } => {
                Err(self.internal("an activation attempt requires structural result storage"))
            }
            ExpressionKind::ReleaseActivationClaim { claim } => {
                let root = continuing!(self.record(claim));
                let operation = self.operation_identity(source);
                // Psi's claims plan installs the exact claim this release
                // consumes; until then the operation names a placeholder.
                let placeholder = semantic_vocabulary::ClaimId::new(1)
                    .ok_or_else(|| self.internal("claim identity placeholder"))?;
                self.emit(
                    operation,
                    None,
                    OperationKind::ReleaseActivationClaim {
                        source: terminal_psi::StructuralArgument::whole(
                            root,
                            terminal_psi::StructuralAccess::Owned,
                        ),
                        claim: placeholder,
                    },
                )
                .map(Reached::Value)
            }
            ExpressionKind::NativeCodeLayout { .. } => {
                Err(self.internal("a native code layout requires structural result storage"))
            }
            ExpressionKind::MachineAddress { machine } => {
                let scalar_type = self.result_type(expression)?;
                let operation = self.operation_identity(source);
                self.emit(
                    operation,
                    Some(scalar_type),
                    OperationKind::MachineAddress { machine: *machine },
                )
                .map(Reached::Value)
            }
            ExpressionKind::Referent(_) => self.read_referent(expression),
            ExpressionKind::Field { base, field } => self.read_field(base, *field, expression),
            ExpressionKind::StorageLocation {
                query,
                place,
                first_element,
                first_element_contract,
                ..
            } => self.storage_location(
                *query,
                place,
                *first_element,
                first_element_contract.as_deref(),
                self.result_type(expression)?,
                source,
            ),
            ExpressionKind::CollectionMeasure { base, measure } => {
                self.measure_collection(base, *measure, source)
            }
            ExpressionKind::ByteSequencePredicate { base, predicate } => {
                self.byte_sequence_predicate(base, *predicate, source)
            }
            ExpressionKind::ScalarApplication { application } => {
                let scalar_type = self.result_type(expression)?;
                let operation = self.operation_identity(source);
                self.emit(
                    operation,
                    Some(scalar_type),
                    OperationKind::ReadScalarApplication {
                        application: *application,
                    },
                )
                .map(Reached::Value)
            }
            ExpressionKind::ByteElement {
                base,
                index,
                contract,
                ..
            } => self.read_byte_element(base, index, contract, source),
            ExpressionKind::ByteWordLoad { base, index, bits } => {
                self.read_byte_word(base, index, *bits, source)
            }
            ExpressionKind::ByteWordStore {
                base,
                index,
                value,
                bits,
            } => self.write_byte_word(base, index, value, *bits, source),
            ExpressionKind::CpuHint {
                primitive,
                operands,
            } => {
                use language_core::ReferenceAccess;
                use language_core::sealed_intrinsics::CpuHintPrimitive::*;
                match (primitive, operands.as_ref()) {
                    (StoreStreamU8x16 | StoreStreamF32x8, [destination, value]) => {
                        let (
                            ExpressionKind::Borrow {
                                access: ReferenceAccess::Mutable,
                                place: destination,
                                ..
                            },
                            ExpressionKind::Borrow {
                                access: ReferenceAccess::Shared,
                                place: value,
                                ..
                            },
                        ) = (&destination.kind, &value.kind)
                        else {
                            return Err(self.internal("streaming store lost its checked loans"));
                        };
                        continuing!(self.store_with_streaming(destination, value, source, true,));
                        Ok(Reached::Value(Value::Unit))
                    }
                    (PrefetchReadT0 | PrefetchReadNta, [operand]) => {
                        let ExpressionKind::Borrow {
                            access: ReferenceAccess::Shared,
                            place,
                            ..
                        } = &operand.kind
                        else {
                            return Err(self.internal("prefetch lost its checked shared loan"));
                        };
                        let backing = continuing!(self.record(place));
                        let id = self.operation_identity(source);
                        self.emit(
                            id,
                            None,
                            OperationKind::RegisterAccess {
                                service: None,
                                event: terminal_psi::RegisterAccessEvent::PrefetchRead {
                                    source: backing,
                                    streaming: *primitive == PrefetchReadNta,
                                },
                            },
                        )?;
                        self.retire_homes(&[backing], source)?;
                        Ok(Reached::Value(Value::Unit))
                    }
                    (CpuPause, []) => {
                        let id = self.operation_identity(source);
                        self.emit(
                            id,
                            None,
                            OperationKind::RegisterAccess {
                                service: None,
                                event: terminal_psi::RegisterAccessEvent::CpuPause,
                            },
                        )?;
                        Ok(Reached::Value(Value::Unit))
                    }
                    _ => Err(self.internal("cache operation has no checked realization")),
                }
            }
            ExpressionKind::CollectionSubslice { .. } | ExpressionKind::CollectionView { .. } => {
                Err(self.internal("a byte descriptor is used as a scalar"))
            }
            ExpressionKind::CollectionFixedArray { .. } => {
                Err(self.internal("a fixed-array reference is used as a scalar"))
            }
            ExpressionKind::Payload { base, case, field } => {
                self.read_payload(base, *case, *field, expression)
            }
            ExpressionKind::IsCase { subject, case } => {
                self.case_membership(subject, *case, self.result_type(expression)?, source)
            }
            ExpressionKind::Match {
                subjects,
                arms,
                default,
            } => {
                // Unit matches have no result parameter; returning arms jump to the join block.
                let result_type = match expression.result {
                    None => None,
                    Some(_) => Some(ValueType::plain(self.result_type(expression)?)),
                };
                self.match_value(subjects, arms, default.as_deref(), result_type, source)
            }
            // Arm blocks restore their bound slots on exit, and the join's
            // ownership plan cleans up block-local storage on the outgoing edge.
            ExpressionKind::Block { statements, value } => {
                for statement in statements.iter() {
                    continuing!(self.statement(statement));
                }
                if let Some(value) = value {
                    self.expression(value)
                } else {
                    Ok(Reached::Value(Value::Unit))
                }
            }
            ExpressionKind::SavedSubject(capture) => {
                let value = self
                    .scalar_subjects
                    .iter()
                    .rev()
                    .find(|(owner, _)| owner == capture)
                    .map(|(_, value)| *value)
                    .ok_or_else(|| {
                        self.internal("a scalar saved subject is outside its match capture")
                    })?;
                Ok(Reached::Value(Value::Scalar(value)))
            }
            ExpressionKind::ByteLiteral(_)
            | ExpressionKind::Array { .. }
            | ExpressionKind::PackedInteger { .. }
            | ExpressionKind::Record { .. }
            | ExpressionKind::Case { .. } => Err(self.internal("a data literal has a scalar type")),
            ExpressionKind::Borrow { .. }
            | ExpressionKind::EstablishAccessReference { .. }
            | ExpressionKind::OwnedTemporary { .. } => {
                Err(self.internal("a loan outside a call's arguments"))
            }
            ExpressionKind::Not(operand) => {
                let operand = continuing!(self.scalar(operand));
                let operation = self.operation_identity(source);
                self.emit(operation, result, OperationKind::BooleanNot { operand })
                    .map(Reached::Value)
            }
            ExpressionKind::BitwiseNot(operand) => {
                let operand = continuing!(self.scalar(operand));
                let operation = self.operation_identity(source);
                self.emit(
                    operation,
                    result,
                    OperationKind::IntegerBitwiseNot { operand },
                )
                .map(Reached::Value)
            }
            ExpressionKind::IntegerBitOp {
                operation: bit_op,
                operand,
            } => {
                let operand = continuing!(self.scalar(operand));
                let operation = self.operation_identity(source);
                self.emit(
                    operation,
                    result,
                    OperationKind::IntegerBitOp {
                        operation: *bit_op,
                        operand,
                    },
                )
                .map(Reached::Value)
            }
            ExpressionKind::Cast(operand_expression) => {
                let operand = continuing!(self.scalar(operand_expression));
                let from_scalar = self.result_type(operand_expression)?;
                if from_scalar.is_boolean()
                    && let Some(to_scalar) = result
                    && to_scalar.is_boolean()
                {
                    let converted = self.logical_result(operand, to_scalar, source)?;
                    return Ok(Reached::Value(Value::Scalar(converted)));
                }
                if let Some(to_scalar) = result
                    && let Some(pair) = terminal_semantics::ScalarRepresentationViewPair::classify(
                        from_scalar,
                        to_scalar,
                    )
                    && !pair.requires_landing()
                {
                    let operation = self.operation_identity(source);
                    return self
                        .emit(
                            operation,
                            result,
                            OperationKind::ScalarRepresentationView {
                                operand,
                                landing_obligation: None,
                            },
                        )
                        .map(Reached::Value);
                }
                let (ScalarType::Integer(from), Some(ScalarType::Integer(to))) =
                    (from_scalar, result)
                else {
                    return Err(self.internal("a cast between unsupported scalar carriers"));
                };
                let operation = self.operation_identity(source);
                // Widening is total; other integer casts require an exactness
                // proof that the value fits in the target type.
                let kind = if from.can_widen_to(to) {
                    OperationKind::IntegerWiden { operand }
                } else if from != to && from.can_exact_cast_to(to) {
                    OperationKind::IntegerExactCast {
                        operand,
                        obligation: self.safety(operation, source)?,
                    }
                } else {
                    return Err(self.internal("a cast with no exact conversion"));
                };
                self.emit(operation, result, kind).map(Reached::Value)
            }
            // Policy-only requalification keeps the same value without emitting an op.
            ExpressionKind::Requalify(operand) => {
                let scalar_type = self.result_type(operand)?;
                let operand = continuing!(self.scalar(operand));
                self.establish_predicates(
                    operand,
                    scalar_type,
                    expression
                        .result
                        .ok_or_else(|| self.internal("a cast has no result type"))?
                        .qualification(),
                    &[],
                    &[],
                    None,
                    source,
                )
                .map(|value| Reached::Value(Value::Scalar(value)))
            }
            ExpressionKind::RequireValueIndices { .. } => {
                Err(self.internal("a value-index check has a scalar type"))
            }
            ExpressionKind::Establish {
                operand,
                clauses,
                const_values,
                stated,
            } => {
                let scalar_type = self.result_type(operand)?;
                let operand = continuing!(self.scalar(operand));
                self.establish_predicates(
                    operand,
                    scalar_type,
                    expression
                        .result
                        .ok_or_else(|| self.internal("a cast has no result type"))?
                        .qualification(),
                    clauses,
                    const_values,
                    Some(stated),
                    source,
                )
                .map(|value| Reached::Value(Value::Scalar(value)))
            }
            ExpressionKind::Strict {
                operation,
                policy,
                left: left_expression,
                right,
            } => {
                // Byte views and payload-free sums use intrinsic storage equality.
                if matches!(left_expression.result, Some(ValueType::Record(..))) {
                    if policy.is_some() || !matches!(operation, Strict::Equal | Strict::NotEqual) {
                        return Err(self.internal("a structural comparison requires == or !="));
                    }
                    let equal = continuing!(self.structural_equal(left_expression, right, source));
                    if *operation == Strict::Equal {
                        let Value::Scalar(value) = equal else {
                            return Err(self.internal("a structural equality produced no value"));
                        };
                        let carrier = self.result_type(expression)?;
                        let truth = self.logical_result(value, carrier, source)?;
                        return Ok(Reached::Value(Value::Scalar(truth)));
                    }
                    return self
                        .negate_equality(equal, result, source)
                        .map(Reached::Value);
                }
                let mut spine = Vec::new();
                let mut cursor = expression;
                while let ExpressionKind::Strict {
                    left: inner_left, ..
                } = &cursor.kind
                    && !matches!(inner_left.result, Some(ValueType::Record(..)))
                {
                    spine.push(cursor);
                    cursor = inner_left;
                }
                let mut left = continuing!(self.scalar(cursor));
                let mut last_value = Value::Scalar(left);
                let last_index = spine.len().saturating_sub(1);
                for (step, node) in spine.into_iter().rev().enumerate() {
                    let ExpressionKind::Strict { right, .. } = &node.kind else {
                        unreachable!();
                    };
                    let right = continuing!(self.scalar(right));
                    if step < last_index {
                        let raw = self
                            .strict_expression(node, left, right)
                            .map_err(|failure| expression_refusal(node.source, failure))?;
                        let Value::Scalar(scalar) = raw else {
                            return Err(
                                self.internal("a scalar expression produced no scalar value")
                            );
                        };
                        left = self
                            .finish_scalar_qualification(node, scalar)
                            .map_err(|failure| expression_refusal(node.source, failure))?;
                        last_value = Value::Scalar(left);
                    } else {
                        last_value = self.strict_expression(node, left, right)?;
                    }
                }
                Ok(Reached::Value(last_value))
            }
            ExpressionKind::ShortCircuit {
                conjunction,
                left,
                right,
            } => self.short_circuit(*conjunction, left, right, self.result_type(expression)?),
            ExpressionKind::Call {
                callee,
                required_contract,
                static_reach_binding,
                static_reach_arguments,
                forwarded_binders,
                proof_arguments,
                arguments,
                designated,
            } => self.call(
                callee,
                *required_contract,
                arguments,
                *designated,
                expression.result,
                (
                    source,
                    *static_reach_binding,
                    static_reach_arguments,
                    forwarded_binders,
                    proof_arguments,
                ),
                expression.call_context.unwrap_or_default(),
            ),
        }
    }

    /// Lowers an arithmetic or shift operation under its overflow policy.
    ///
    /// Wrapping reduces overflow modulo the type width; Saturating clamps to
    /// type bounds, without defining invalid operands like division by zero
    /// (numeric_values.md). Wrapping/Saturating add, sub, mul, and Wrapping
    /// shifts are total; divide and remainder still require safety checks
    /// (`integer_policy_bridge`). Saturating left shifts keep the exact shift
    /// count check and compute the clamped value via shared primitives.
    fn policy_operation(
        &mut self,
        strict: Strict,
        policy: Policy,
        left: ValueId,
        right: ValueId,
        result: Option<ScalarType>,
        source: SourceOrigin,
    ) -> Checked<Value> {
        // Wrapping and saturating require a fixed-width integer (numeric_values.md).
        // Unbounded `i`/`u` are rejected; parameter-width integers keep their
        // symbolic `ScalarTerm` and `TrappingInteger` rules.
        if result
            .and_then(|scalar| scalar.as_integer())
            .is_some_and(|integer| integer.width().is_none())
        {
            return Err(crate::reject(
                self.id,
                source,
                "policy arithmetic requires a fixed-width integer",
            ));
        }
        if policy == Policy::Saturating && crate::policy::shifts(strict) {
            let carrier = result
                .and_then(|scalar| scalar.as_integer())
                .ok_or_else(|| self.internal("a saturating shift has no integer result"))?;
            if strict == Strict::ShiftRight {
                return self.strict(
                    strict,
                    ScalarType::Integer(carrier),
                    left,
                    right,
                    result,
                    source,
                );
            }
            let Ok(closed) = carrier.try_into() else {
                return Err(refuse(
                    self.id,
                    self.current.map_or(Construct::Machine, Construct::Block),
                    Unserved::Expression(
                        "saturating left shift requires a closed fixed-width integer",
                    ),
                ));
            };
            let mut computation = IntegerOperations {
                lowering: self,
                source,
            };
            return crate::policy::saturating_shift_left(&mut computation, closed, left, right)
                .map(Value::Scalar);
        }
        let operation = self.operation_identity(source);
        // Emit total policy operations directly.
        if let Some(kind) = crate::policy::total(strict, policy, left, right) {
            return self.emit(operation, result, kind);
        }
        if policy == Policy::Trapping {
            return self.trapping(operation, strict, left, right, result, source);
        }
        let kind = match (strict, policy) {
            (Strict::Divide, Policy::Wrapping) => OperationKind::WrappingIntegerDivide {
                left,
                right,
                obligation: self.safety(operation, source)?,
            },
            (Strict::Divide, Policy::Saturating) => OperationKind::SaturatingIntegerDivide {
                left,
                right,
                obligation: self.safety(operation, source)?,
            },
            (Strict::Remainder, Policy::Wrapping) => OperationKind::WrappingIntegerRemainder {
                left,
                right,
                obligation: self.safety(operation, source)?,
            },
            (Strict::Remainder, Policy::Saturating) => OperationKind::SaturatingIntegerRemainder {
                left,
                right,
                obligation: self.safety(operation, source)?,
            },
            // All total and Trapping operations are handled above; no other ops take a policy.
            (_, Policy::Trapping)
            | (
                Strict::Add
                | Strict::Subtract
                | Strict::Multiply
                | Strict::ShiftLeft
                | Strict::ShiftRight
                | Strict::BitwiseAnd
                | Strict::BitwiseOr
                | Strict::BitwiseXor
                | Strict::Equal
                | Strict::NotEqual
                | Strict::Less
                | Strict::LessOrEqual
                | Strict::Greater
                | Strict::GreaterOrEqual,
                _,
            ) => return Err(self.internal("a policy on an operation that has none")),
        };
        self.emit(operation, result, kind)
    }

    /// Lowers a `Trapping` arithmetic or shift op as a `TrappingInteger` `Trap`
    /// site (numeric_values.md). Requires coverage by the machine's `Trap`
    /// crash route unless path facts disprove the trap condition (effects.md).
    /// Terminal semantics defines the trap condition and normal result.
    fn trapping(
        &mut self,
        operation: OperationId,
        strict: Strict,
        left: ValueId,
        right: ValueId,
        result: Option<ScalarType>,
        source: SourceOrigin,
    ) -> Checked<Value> {
        use terminal_psi::TrappingIntegerOperation as Trapping;
        let primitive = match strict {
            Strict::Add => Trapping::Add { left, right },
            Strict::Subtract => Trapping::Subtract { left, right },
            Strict::Multiply => Trapping::Multiply { left, right },
            Strict::Divide => Trapping::Divide { left, right },
            Strict::Remainder => Trapping::Remainder { left, right },
            Strict::ShiftLeft => Trapping::ShiftLeft {
                value: left,
                count: right,
            },
            Strict::ShiftRight => Trapping::ShiftRight {
                value: left,
                count: right,
            },
            Strict::BitwiseAnd
            | Strict::BitwiseOr
            | Strict::BitwiseXor
            | Strict::Equal
            | Strict::NotEqual
            | Strict::Less
            | Strict::LessOrEqual
            | Strict::Greater
            | Strict::GreaterOrEqual => {
                return Err(self.internal("a Trapping policy on an operation that has none"));
            }
        };
        let before = self.here()?;
        self.obligation(
            ObligationKind::CrashCoverage {
                site: terminal_check_tables::obligations::CrashSite::Operation(operation),
                cause: semantic_vocabulary::CrashCause::Trap,
            },
            before,
            source,
        );
        self.emit(
            operation,
            result,
            OperationKind::TrappingInteger {
                operation: primitive,
            },
        )
    }

    /// Lowers a strict or policy binary expression. Shared by bodies and
    /// ranking observations so wrapping/saturating ops are not turned into exact ops.
    pub(super) fn strict_expression(
        &mut self,
        expression: &Expression,
        left: ValueId,
        right: ValueId,
    ) -> Checked<Value> {
        let ExpressionKind::Strict {
            operation,
            policy,
            left: operand,
            ..
        } = &expression.kind
        else {
            return Err(self.internal("a strict operation has no expression selection"));
        };
        let result = match expression.result {
            Some(ValueType::Scalar(scalar_type, _)) => Some(scalar_type),
            None => None,
            _ => return Err(self.internal("a strict operation has a non-scalar result")),
        };
        if let Some(policy) = policy {
            self.policy_operation(*operation, *policy, left, right, result, expression.source)
        } else {
            self.strict(
                *operation,
                self.result_type(operand)?,
                left,
                right,
                result,
                expression.source,
            )
        }
    }

    pub(super) fn strict(
        &mut self,
        strict: Strict,
        operand_type: ScalarType,
        left: ValueId,
        right: ValueId,
        result: Option<ScalarType>,
        source: SourceOrigin,
    ) -> Checked<Value> {
        let operation = self.operation_identity(source);
        let kind = match strict {
            Strict::Add => OperationKind::ExactIntegerAdd {
                left,
                right,
                obligation: self.safety(operation, source)?,
            },
            Strict::Subtract => OperationKind::ExactIntegerSubtract {
                left,
                right,
                obligation: self.safety(operation, source)?,
            },
            Strict::Multiply => OperationKind::ExactIntegerMultiply {
                left,
                right,
                obligation: self.safety(operation, source)?,
            },
            Strict::Divide => OperationKind::ExactIntegerDivide {
                left,
                right,
                obligation: self.safety(operation, source)?,
            },
            Strict::Remainder => OperationKind::ExactIntegerRemainder {
                left,
                right,
                obligation: self.safety(operation, source)?,
            },
            Strict::ShiftLeft => OperationKind::ExactIntegerShiftLeft {
                value: left,
                count: right,
                obligation: self.safety(operation, source)?,
            },
            Strict::ShiftRight => OperationKind::ExactIntegerShiftRight {
                value: left,
                count: right,
                obligation: self.safety(operation, source)?,
            },
            Strict::BitwiseAnd => OperationKind::IntegerBitwiseAnd { left, right },
            Strict::BitwiseOr => OperationKind::IntegerBitwiseOr { left, right },
            Strict::BitwiseXor => OperationKind::IntegerBitwiseXor { left, right },
            Strict::Equal | Strict::NotEqual => match operand_type {
                ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => {
                    OperationKind::BooleanEqual { left, right }
                }
                ScalarType::Integer(_) => OperationKind::IntegerEqual { left, right },
                ScalarType::IeeeFloat(_) => OperationKind::IeeeFloatCompare {
                    comparison: semantic_vocabulary::IeeeFloatComparisonOperation::Equal,
                    left,
                    right,
                },
                ScalarType::Callable(_) => {
                    return Err(crate::publication::identity(
                        self.id,
                        "callable equality reached lowering",
                    ));
                }
            },
            Strict::Less => match operand_type {
                ScalarType::IeeeFloat(_) => OperationKind::IeeeFloatCompare {
                    comparison: semantic_vocabulary::IeeeFloatComparisonOperation::Less,
                    left,
                    right,
                },
                _ => OperationKind::IntegerLessThan { left, right },
            },
            Strict::LessOrEqual => match operand_type {
                ScalarType::IeeeFloat(_) => OperationKind::IeeeFloatCompare {
                    comparison: semantic_vocabulary::IeeeFloatComparisonOperation::LessOrEqual,
                    left,
                    right,
                },
                _ => OperationKind::IntegerLessOrEqual { left, right },
            },
            // Lower `a > b` as `b < a`; operands were already evaluated left to right.
            Strict::Greater => match operand_type {
                ScalarType::IeeeFloat(_) => OperationKind::IeeeFloatCompare {
                    comparison: semantic_vocabulary::IeeeFloatComparisonOperation::Greater,
                    left,
                    right,
                },
                _ => OperationKind::IntegerLessThan {
                    left: right,
                    right: left,
                },
            },
            Strict::GreaterOrEqual => match operand_type {
                ScalarType::IeeeFloat(_) => OperationKind::IeeeFloatCompare {
                    comparison: semantic_vocabulary::IeeeFloatComparisonOperation::GreaterOrEqual,
                    left,
                    right,
                },
                _ => OperationKind::IntegerLessOrEqual {
                    left: right,
                    right: left,
                },
            },
        };
        if strict != Strict::NotEqual {
            return self.emit(operation, result, kind);
        }
        let equal = self.emit(operation, result.or(Some(ScalarType::UnsizedBoolean)), kind)?;
        self.negate_equality(equal, result, source)
    }

    /// Scalar and structural comparisons both implement inequality by
    /// negating the completed equality once, after both operands ran.
    fn negate_equality(
        &mut self,
        equal: Value,
        result: Option<ScalarType>,
        source: SourceOrigin,
    ) -> Checked<Value> {
        let Value::Scalar(equal) = equal else {
            return Err(self.internal("an equality produced no value"));
        };
        let negation = self.operation_identity(source);
        self.emit(
            negation,
            result,
            OperationKind::BooleanNot { operand: equal },
        )
    }
}

/// Emits the primitive ops defining a saturating shift, attaching safety checks
/// to each partial step.
struct IntegerOperations<'a, 'program> {
    lowering: &'a mut Lowering<'program>,
    source: SourceOrigin,
}

impl crate::policy::IntegerComputation for IntegerOperations<'_, '_> {
    type Value = ValueId;
    type Error = terminal_check_tables::Refusal;

    fn constant(
        &mut self,
        carrier: semantic_vocabulary::IntegerType,
        value: semantic_vocabulary::IntegerValue,
    ) -> Checked<ValueId> {
        let operation = self.lowering.operation_identity(self.source);
        let value = self.lowering.emit(
            operation,
            Some(ScalarType::Integer(carrier)),
            OperationKind::IntegerConstant { value },
        )?;
        match value {
            Value::Scalar(value) => Ok(value),
            _ => Err(self
                .lowering
                .internal("an integer constant has no scalar result")),
        }
    }

    fn constant_big(
        &mut self,
        carrier: semantic_vocabulary::IntegerType,
        value: &bignum::BigInt,
    ) -> Checked<ValueId> {
        if let Some(compact) = carrier.compact_literal(value) {
            return self.constant(carrier, compact);
        }
        let value = self.lowering.emit_wide_integer(
            value,
            Some(ScalarType::Integer(carrier)),
            self.source,
        )?;
        match value {
            Value::Scalar(value) => Ok(value),
            _ => Err(self
                .lowering
                .internal("a wide integer constant has no scalar result")),
        }
    }

    fn binary(
        &mut self,
        operation: Strict,
        policy: Option<Policy>,
        carrier: semantic_vocabulary::IntegerType,
        left: ValueId,
        right: ValueId,
    ) -> Checked<ValueId> {
        let scalar = ScalarType::Integer(carrier);
        let value = match policy {
            Some(policy) => self.lowering.policy_operation(
                operation,
                policy,
                left,
                right,
                Some(scalar),
                self.source,
            )?,
            None => {
                self.lowering
                    .strict(operation, scalar, left, right, Some(scalar), self.source)?
            }
        };
        match value {
            Value::Scalar(value) => Ok(value),
            _ => Err(self
                .lowering
                .internal("an integer computation has no scalar result")),
        }
    }
}

#[test]
fn internal_refusals_keep_the_innermost_authored_expression() {
    use source_text::{SourceId, SourceSpan, Span};
    use terminal_check_tables::RefusalSite;

    let site = |start, end| {
        SourceOrigin::of(SourceSpan {
            source_id: SourceId(1),
            span: Span { start, end },
        })
    };
    let missing = Refusal::at(RefusalReason::ForeignIdentity, RefusalSite::Program, "cast");
    let synthetic = expression_refusal(site(0, 0), missing.clone());
    assert_eq!(synthetic, missing);
    let operand = site(12, 26);
    let child = expression_refusal(operand, synthetic);
    let outer = expression_refusal(site(5, 30), child);
    assert_eq!(outer, missing.with_source_span(operand.span()));

    let rule = Refusal::at(RefusalReason::Violation, RefusalSite::Program, "rule");
    assert_eq!(expression_refusal(operand, rule.clone()), rule);
}
