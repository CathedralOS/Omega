//! This reader checks each materialized constant's type, case and values.
//! Source completion links computed values to their invocation receipts
//! before it freezes the typed source. The lowered checker judges the exact
//! retained initializer as an ordinary machine.
//! A declared domain on a leaf arrives as the `as +D` entry that
//! materialization wrote, and is judged as any other such cast.
use crate::read::refuse_at;

use crate::source_state::constant::ConstDeclaration;
use application_identity::const_value::DecodedCanonicalConstValue;
use application_identity::const_value::decode_declaration_value;
use numeric_literals::FloatFormat;
use semantic_vocabulary::{IeeeFloatValue, IntegerValue, MachineId, ScalarType};
use terminal_check_tables::Checked;

use crate::Unserved;
use crate::body::{Expression, ExpressionKind, ValueType};
use crate::read::Program;

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScalarApplicationSource {
    Layout(terminal_psi::ScalarApplication),
    Evaluation {
        entry: symbols::SymbolHandle,
        scalar_type: ScalarType,
    },
}

#[derive(Default)]
pub(crate) struct ScalarApplications {
    sources: Vec<ScalarApplicationSource>,
    declarations: terminal_psi::ScalarApplications,
}

impl ScalarApplications {
    fn register(
        &mut self,
        source: ScalarApplicationSource,
    ) -> Result<semantic_vocabulary::ScalarApplicationId, &'static str> {
        let position = self
            .sources
            .iter()
            .position(|existing| *existing == source)
            .unwrap_or(self.sources.len());
        let application = u64::try_from(position)
            .ok()
            .and_then(|position| position.checked_add(1))
            .and_then(semantic_vocabulary::ScalarApplicationId::new)
            .ok_or("scalar application namespace is exhausted")?;
        if position == self.sources.len() {
            self.sources.push(source);
        }
        Ok(application)
    }

    pub(in crate::read) fn layout(
        &mut self,
        subject: semantic_vocabulary::StructuralTypeId,
        measurement: terminal_psi::LayoutMeasurement,
        scalar_type: ScalarType,
    ) -> Result<semantic_vocabulary::ScalarApplicationId, &'static str> {
        self.register(ScalarApplicationSource::Layout(
            terminal_psi::ScalarApplication::LayoutObservation {
                subject,
                measurement,
                semantics_version: terminal_psi::LayoutMeasurement::SEMANTICS_VERSION,
                scalar_type,
            },
        ))
    }

    pub(in crate::read) fn scalar_type(
        &self,
        application: semantic_vocabulary::ScalarApplicationId,
    ) -> Option<ScalarType> {
        let index = usize::try_from(application.get().checked_sub(1)?).ok()?;
        match self.sources.get(index)? {
            ScalarApplicationSource::Layout(declaration) => declaration.scalar_type(),
            ScalarApplicationSource::Evaluation { scalar_type, .. } => Some(*scalar_type),
        }
    }

    pub(crate) fn published(&self) -> Result<terminal_psi::ScalarApplications, &'static str> {
        if self.sources.len() != self.declarations.declarations().len() {
            return Err("scalar applications still await their exact evaluation entries");
        }
        Ok(self.declarations.clone())
    }
}

impl Program<'_> {
    /// Signatures reserve their machine ID before their types are read.
    /// Discover these separate evaluator bodies between complete reads so the
    /// application cannot take the signature's reserved machine coordinate.
    pub(crate) fn resolve_scalar_applications(&mut self, id: MachineId) -> Checked<()> {
        let unserved = |reason| refuse_at(id, Unserved::Declaration(reason));
        while let Some(source) = self
            .scalar_applications
            .sources
            .get(self.scalar_applications.declarations.declarations().len())
            .copied()
        {
            let declaration = match source {
                ScalarApplicationSource::Layout(declaration) => declaration,
                ScalarApplicationSource::Evaluation { entry, scalar_type } => {
                    terminal_psi::ScalarApplication::Evaluate {
                        entry: self.machine(entry)?.into(),
                        scalar_type,
                    }
                }
            };
            self.scalar_applications
                .declarations
                .insert(declaration)
                .map_err(unserved)?;
        }
        Ok(())
    }

    pub(in crate::read) fn scalar_evaluation(
        &mut self,
        id: MachineId,
        entry: symbols::SymbolHandle,
        expression: crate::source_state::expression::ExpressionHandle,
        result_type: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<(semantic_vocabulary::ScalarApplicationId, ScalarType)> {
        let unserved = |reason| refuse_at(id, Unserved::Declaration(reason));
        let (_, state) = self.declaration(id, entry)?;
        let [crate::source_state::statement::StatementNode::Transition(transition)] =
            self.typed.statement_table.statements(state.statement_nodes)
        else {
            return Err(unserved("scalar evaluation has no exact value transition"));
        };
        if state.return_type != result_type
            || !self.typed.state_parameters(state).is_empty()
            || self
                .typed
                .statement_table
                .transition_target(transition.target)
                != &crate::source_state::statement::TransitionTargetNode::Value(expression)
        {
            return Err(unserved(
                "scalar evaluation differs from its retained computation",
            ));
        }
        let ValueType::Scalar(scalar_type, crate::body::Qualification::NONE) =
            self.value_type(id, result_type)?
        else {
            return Err(unserved(
                "scalar evaluation has no unqualified scalar carrier",
            ));
        };
        let application = self
            .scalar_applications
            .register(ScalarApplicationSource::Evaluation { entry, scalar_type })
            .map_err(unserved)?;
        Ok((application, scalar_type))
    }

    pub(in crate::read) fn deferred_scalar_constant(
        &mut self,
        id: MachineId,
        constant: &ConstDeclaration,
    ) -> Checked<(semantic_vocabulary::ScalarApplicationId, ScalarType)> {
        let unserved = |reason| refuse_at(id, Unserved::Declaration(reason));
        if !self
            .typed
            .tables
            .machines
            .is_valid(constant.evaluation_entry)
        {
            return Err(unserved(
                "target constant has no exact retained initializer",
            ));
        }
        let entry = self
            .typed
            .tables
            .machines
            .get(constant.evaluation_entry)
            .symbol;
        if !self.typed.symbols.symbols().nodes().is_valid(entry)
            || self.typed.symbols.get(entry).generated_from != constant.symbol
        {
            return Err(unserved(
                "target constant initializer belongs to another declaration",
            ));
        }
        self.scalar_evaluation(
            id,
            entry,
            constant.evaluation_expression,
            constant.declared_type,
        )
    }

    pub(in crate::read) fn subject_constant(
        &mut self,
        id: MachineId,
        constant: &ConstDeclaration,
    ) -> Checked<()> {
        let unserved = |what| refuse_at(id, Unserved::Declaration(what));
        if let Some((selected, value)) = self
            .typed
            .named_record_constant_value(constant)
            .map_err(|reason| crate::read::unavailable(id, reason))?
        {
            if constant.evaluation_entry.is_valid()
                || constant.evaluation_expression.is_valid()
                || constant.pending_target_observation
                || constant.materialized_initializer != constant.authored_initializer
                || constant
                    .evaluated_value
                    .as_ref()
                    .and_then(numeric_literals::EvaluatedConstant::encoding)
                    != Some(value.encoding.as_str())
            {
                return Err(unserved(
                    "constant operation record differs from its selected fields",
                ));
            }
            match selected.target {
                crate::source_state::trait_definition::StaticRecordTarget::Implementation(
                    implementation,
                ) => {
                    if !self.conformance_declaration(id, implementation)? {
                        return Err(unserved(
                            "constant operation record has no checked implementation",
                        ));
                    }
                }
                crate::source_state::trait_definition::StaticRecordTarget::BoundarySlotView {
                    slot,
                    ..
                } => {
                    let declaration = self
                        .typed
                        .trait_definition_by_symbol(slot)
                        .filter(|declaration| declaration.is_boundary)
                        .ok_or_else(|| {
                            unserved("constant boundary-slot view lost its boundary declaration")
                        })?;
                    self.claim_boundary_trait(id, declaration)?;
                }
            }
            return Ok(());
        }
        let carrier = self.value_type(id, constant.declared_type)?;
        if self.typed.stored_value_multiplicity(constant.declared_type)
            != language_core::Multiplicity::Unrestricted
        {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(constant.initializer_source_span),
                "a constant's type must permit copying",
            ));
        }
        if matches!(carrier, ValueType::Rigid(_)) {
            return Err(unserved("constant requires its pure snapshot materializer"));
        }
        if constant.pending_target_observation && constant.evaluated_value.is_none() {
            self.deferred_scalar_constant(id, constant)?;
            return Ok(());
        }
        if let Ok(Some(bound)) = self.typed.named_bound_callable_selection(constant.symbol) {
            self.machine_value(
                id,
                &bound,
                crate::SourceOrigin::of(constant.initializer_source_span),
            )?;
            return Ok(());
        }
        let value = constant
            .evaluated_value
            .as_ref()
            .and_then(numeric_literals::EvaluatedConstant::encoding)
            .and_then(decode_declaration_value)
            .ok_or_else(|| unserved("constant has no evaluated canonical value"))?;
        if !self
            .typed
            .expression_table
            .expression_is_valid(constant.materialized_initializer)
        {
            return Err(unserved("constant has no materialized initializer"));
        }
        let initializer = if constant.evaluation_entry.is_valid() {
            if !self
                .typed
                .tables
                .machines
                .is_valid(constant.evaluation_entry)
            {
                return Err(unserved("constant lost its retained initializer entry"));
            }
            let retained = self.typed.tables.machines.get(constant.evaluation_entry);
            if !self
                .typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(retained.symbol)
                || self.typed.symbols.get(retained.symbol).generated_from != constant.symbol
            {
                return Err(unserved(
                    "constant initializer belongs to another declaration",
                ));
            }
            let actual = self
                .typed
                .machine_by_symbol(retained.symbol)
                .filter(|actual| *actual == retained)
                .ok_or_else(|| unserved("constant initializer is not its actual source machine"))?;
            let Some([state]) = self.typed.machine_states(actual).as_array() else {
                return Err(unserved("constant initializer has no unique entry"));
            };
            let [crate::source_state::statement::StatementNode::Transition(transition)] =
                self.typed.statement_table.statements(state.statement_nodes)
            else {
                return Err(unserved(
                    "constant initializer has no exact value transition",
                ));
            };
            if state.return_type != constant.declared_type
                || !self.typed.state_parameters(state).is_empty()
                || self
                    .typed
                    .statement_table
                    .transition_target(transition.target)
                    != &crate::source_state::statement::TransitionTargetNode::Value(
                        constant.evaluation_expression,
                    )
            {
                return Err(unserved(
                    "constant initializer differs from its retained computation",
                ));
            }
            // Reading an expression checks its carrier and selections; its
            // construction obligations are discharged only in a machine body.
            // Root this exact initializer even when the constant is reached
            // from a dependency rather than through the subject's machines.
            Some(self.machine(actual.symbol)?)
        } else {
            None
        };
        let materialized =
            self.expression(id, &[], constant.materialized_initializer, Some(carrier))?;
        // A callable leaf lowers to a descriptor, which no longer names its
        // source declaration. The typed materialization is compared with
        // the evaluated selection identity instead, leaf by leaf.
        if materialized.result != Some(carrier)
            || !self.constant_agrees(id, &value, &materialized, initializer)?
            || (selects_callable(&value)
                && !self.typed.canonical_const_materialization_matches(
                    constant.declared_type,
                    constant.materialized_initializer,
                    &value,
                ))
        {
            return Err(unserved(
                "constant encoding and materialized carrier differ",
            ));
        }
        Ok(())
    }

    /// Whether the materialized initializer, as the reader typed it, is the
    /// evaluated canonical value leaf by leaf: each integer has the
    /// encoding's carrier and value. An aggregate must name its declared
    /// type and any selected case, then each field agrees with the value
    /// named by its declared symbol. Data with `requires` and
    /// policy-qualified leaves still need their checked obligations. A leaf
    /// with declared domains is compared beneath the entries that added them.
    fn constant_agrees(
        &self,
        id: MachineId,
        value: &DecodedCanonicalConstValue,
        materialized: &Expression,
        initializer: Option<MachineId>,
    ) -> Checked<bool> {
        let qualification = match materialized.result {
            Some(ValueType::Scalar(_, qualification) | ValueType::Record(_, qualification, _)) => {
                qualification
            }
            _ => return Ok(false),
        };
        // Each declared domain was added by an `as +D` entry that the cast
        // reader judged; the value is the operand beneath those entries.
        let mut leaf = materialized;
        while let ExpressionKind::Requalify(operand) | ExpressionKind::Establish { operand, .. } =
            &leaf.kind
        {
            leaf = operand;
        }
        if qualification.is_none() != std::ptr::eq(leaf, materialized) {
            return Ok(false);
        }
        let materialized = leaf;
        Ok(match (value, &materialized.kind) {
            (
                DecodedCanonicalConstValue::Integer {
                    integer_type,
                    value,
                },
                ExpressionKind::Integer(current),
            ) => {
                let Some(ValueType::Scalar(ScalarType::Integer(integer), _)) = materialized.result
                else {
                    return Ok(false);
                };
                crate::read::types::landed_type(*integer_type, id)? == ScalarType::Integer(integer)
                    && match current {
                        IntegerValue::Signed(current) => *value == bignum::BigInt::from(*current),
                        IntegerValue::Unsigned(current) => *value == bignum::BigInt::from(*current),
                    }
            }
            (
                DecodedCanonicalConstValue::Integer {
                    integer_type,
                    value,
                },
                ExpressionKind::WideInteger(current),
            ) => {
                let Some(ValueType::Scalar(ScalarType::Integer(integer), _)) = materialized.result
                else {
                    return Ok(false);
                };
                crate::read::types::landed_type(*integer_type, id)? == ScalarType::Integer(integer)
                    && value == current.as_ref()
            }
            // Its exact selection is compared by `subject_constant`.
            (
                DecodedCanonicalConstValue::StaticCallable { .. },
                ExpressionKind::MachineValue { .. },
            ) => matches!(
                materialized.result,
                Some(ValueType::Scalar(ScalarType::Callable(_), _))
            ),
            (
                DecodedCanonicalConstValue::StaticCallable { .. },
                ExpressionKind::Record { fields, .. },
            ) => {
                let Some(ValueType::Record(structural_type, _, _)) = materialized.result else {
                    return Ok(false);
                };
                let is_finite_family =
                    self.record_sources
                        .get(structural_type)
                        .is_some_and(|source| {
                            self.typed
                                .finite_family_tables
                                .record_fields(source.declaration)
                                .is_some()
                        });
                is_finite_family
                    && !fields.is_empty()
                    && fields.iter().all(|(_, field)| {
                        matches!(field.kind, ExpressionKind::MachineValue { .. })
                            && matches!(
                                field.result,
                                Some(ValueType::Scalar(ScalarType::Callable(_), _))
                            )
                    })
            }
            (DecodedCanonicalConstValue::Boolean(value), ExpressionKind::Boolean(current)) => {
                *value == *current
            }
            (
                DecodedCanonicalConstValue::Float { format, bits },
                ExpressionKind::Float(current),
            ) => match (format, current) {
                (FloatFormat::F32, IeeeFloatValue::Binary32(current)) => {
                    u64::from(*current) == *bits
                }
                (FloatFormat::F64, IeeeFloatValue::Binary64(current)) => *current == *bits,
                _ => false,
            },
            (
                DecodedCanonicalConstValue::Array { values, .. },
                ExpressionKind::Array { elements },
            ) => {
                if values.len() != elements.len() {
                    return Ok(false);
                }
                for (value, element) in values.iter().zip(elements) {
                    if !self.constant_agrees(id, value, element, initializer)? {
                        return Ok(false);
                    }
                }
                true
            }
            (
                DecodedCanonicalConstValue::Record { type_name, fields },
                ExpressionKind::Record {
                    fields: operands, ..
                },
            ) => self.constant_aggregate_agrees(
                id,
                materialized.result,
                type_name,
                None,
                fields,
                operands,
                initializer,
            )?,
            (
                DecodedCanonicalConstValue::Variant {
                    type_name,
                    case_name,
                    fields,
                },
                ExpressionKind::Case {
                    case,
                    fields: operands,
                    ..
                },
            ) => self.constant_aggregate_agrees(
                id,
                materialized.result,
                type_name,
                Some((*case, case_name)),
                fields,
                operands,
                initializer,
            )?,
            _ => false,
        })
    }

    fn constant_aggregate_agrees(
        &self,
        id: MachineId,
        result: Option<ValueType>,
        type_name: &str,
        case: Option<(usize, &str)>,
        fields: &[(String, DecodedCanonicalConstValue)],
        operands: &[(usize, Expression)],
        initializer: Option<MachineId>,
    ) -> Checked<bool> {
        let Some(ValueType::Record(record, ..)) = result else {
            return Ok(false);
        };
        let (Some(row), Some(source)) = (self.records.get(record), self.record_sources.get(record))
        else {
            return Ok(false);
        };
        let Some(declaration) = self.typed.data_definition_by_symbol(source.declaration) else {
            return Ok(false);
        };
        // The canonical value spells a generic declaration with its
        // arguments (`Choice<u64>`). The arguments are already judged: the
        // materialized result is the declared carrier.
        let name = declaration.name.as_str();
        let spelled = type_name == name
            || (!declaration.type_parameters.is_empty()
                && type_name.strip_prefix(name).is_some_and(|arguments| {
                    arguments.starts_with('<') && arguments.ends_with('>')
                }));
        if !spelled {
            return Ok(false);
        }
        // A record's default domain is its authored `requires` and the
        // predicates of its fields' domains (dependent_values.md). A field
        // domain is established by the materialized `as +D` entry, which
        // the cast reader judged with that domain's predicate, so a row
        // whose clauses all come from field domains holds once every field
        // operand carries exactly its declared qualification (checked
        // below). Authored clauses are discharged in the exact retained
        // initializer body, rooted above and judged with ordinary constructors.
        if !row.requires.is_empty()
            && !declaration.requires_facts.is_empty()
            && initializer.is_none()
        {
            return Err(refuse_at(
                id,
                Unserved::Declaration(
                    "constant of data with requires needs its default-domain proof",
                ),
            ));
        }
        let declared_fields = if let Some((position, name)) = case {
            let Some((symbol, payload)) = source.cases.get(position) else {
                return Ok(false);
            };
            if !symbol.is_valid() || self.typed.symbols.name(*symbol) != name {
                return Ok(false);
            }
            payload
        } else {
            &source.fields
        };
        if operands.len() != fields.len() || declared_fields.len() != fields.len() {
            return Ok(false);
        }
        for (position, operand) in operands {
            let Some(symbol) = declared_fields
                .get(*position)
                .filter(|symbol| symbol.is_valid())
            else {
                return Ok(false);
            };
            if case.is_none()
                && row
                    .fields()
                    .get(*position)
                    .map(|field| field.value_type.qualification())
                    != operand.result.map(|result| result.qualification())
            {
                return Ok(false);
            }
            let name = self.typed.symbols.name(*symbol);
            let mut named = fields.iter().filter(|(field, _)| field.as_str() == name);
            let (Some((_, value)), None) = (named.next(), named.next()) else {
                return Ok(false);
            };
            if !self.constant_agrees(id, value, operand, initializer)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Whether a constant value holds a machine selection at any leaf.
fn selects_callable(value: &DecodedCanonicalConstValue) -> bool {
    match value {
        DecodedCanonicalConstValue::StaticCallable { .. } => true,
        DecodedCanonicalConstValue::Array { values, .. } => values.iter().any(selects_callable),
        DecodedCanonicalConstValue::Record { fields, .. }
        | DecodedCanonicalConstValue::Variant { fields, .. } => {
            fields.iter().any(|(_, value)| selects_callable(value))
        }
        DecodedCanonicalConstValue::Integer { .. }
        | DecodedCanonicalConstValue::Boolean(_)
        | DecodedCanonicalConstValue::Float { .. } => false,
    }
}
