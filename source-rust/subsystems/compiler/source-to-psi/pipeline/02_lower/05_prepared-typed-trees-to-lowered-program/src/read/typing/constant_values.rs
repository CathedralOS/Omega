//! Checks each materialized constant's type, case, and leaf values. The
//! lowered-form checker checks the retained initializer as an ordinary machine;
//! domain-qualified leaves arrive as `as +D` casts and are checked normally.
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

fn identity(id: MachineId, detail: impl Into<String>) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(
            id,
            terminal_check_tables::Construct::Machine,
        ),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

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
    /// Resolves deferred scalar evaluator bodies between full signature reads so
    /// they do not collide with a signature's reserved machine ID.
    pub(crate) fn resolve_scalar_applications(&mut self, id: MachineId) -> Checked<()> {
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
                .map_err(|reason| identity(id, reason))?;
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
        let (_, state) = self.declaration(id, entry)?;
        let [crate::source_state::statement::StatementNode::Transition(transition)] =
            self.typed.statement_table.statements(state.statement_nodes)
        else {
            return Err(identity(
                id,
                "scalar evaluation has no exact value transition",
            ));
        };
        if state.return_type != result_type
            || !self.typed.state_parameters(state).is_empty()
            || self
                .typed
                .statement_table
                .transition_target(transition.target)
                != &crate::source_state::statement::TransitionTargetNode::Value(expression)
        {
            return Err(identity(
                id,
                "scalar evaluation differs from its retained computation",
            ));
        }
        let ValueType::Scalar(scalar_type, crate::body::Qualification::NONE) =
            self.value_type(id, result_type)?
        else {
            return Err(refuse_at(
                id,
                Unserved::Declaration("scalar evaluation has no unqualified scalar carrier"),
            ));
        };
        let application = self
            .scalar_applications
            .register(ScalarApplicationSource::Evaluation { entry, scalar_type })
            .map_err(|reason| identity(id, reason))?;
        Ok((application, scalar_type))
    }

    /// Verifies that a constant's retained initializer entry still names the
    /// exact zero-parameter value-transition machine stage 03 generated for it.
    fn verified_constant_entry(
        &self,
        id: MachineId,
        constant: &ConstDeclaration,
    ) -> Checked<symbols::SymbolHandle> {
        if !self
            .typed
            .tables
            .machines
            .is_valid(constant.evaluation_entry)
        {
            return Err(identity(id, "constant lost its retained initializer entry"));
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
            return Err(identity(
                id,
                "constant initializer belongs to another declaration",
            ));
        }
        let actual = self
            .typed
            .machine_by_symbol(retained.symbol)
            .filter(|actual| *actual == retained)
            .ok_or_else(|| identity(id, "constant initializer is not its actual source machine"))?;
        let Some([state]) = self.typed.machine_states(actual).as_array() else {
            return Err(identity(id, "constant initializer has no unique entry"));
        };
        let [crate::source_state::statement::StatementNode::Transition(transition)] =
            self.typed.statement_table.statements(state.statement_nodes)
        else {
            return Err(identity(
                id,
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
            return Err(identity(
                id,
                "constant initializer differs from its retained computation",
            ));
        }
        Ok(actual.symbol)
    }

    pub(in crate::read) fn deferred_scalar_constant(
        &mut self,
        id: MachineId,
        constant: &ConstDeclaration,
    ) -> Checked<(semantic_vocabulary::ScalarApplicationId, ScalarType)> {
        let entry = self.verified_constant_entry(id, constant)?;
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
        let source = crate::SourceOrigin::of(constant.initializer_source_span);
        if let Some((selected, value)) = self
            .typed
            .named_record_constant_value(constant)
            .map_err(|reason| crate::reject(id, source, reason))?
        {
            debug_assert!(
                !constant.evaluation_entry.is_valid(),
                "named_record_constant_value excludes constants with an evaluation entry"
            );
            if constant.evaluation_expression.is_valid()
                || constant.pending_target_observation
                || constant.materialized_initializer != constant.authored_initializer
                || constant
                    .evaluated_value
                    .as_ref()
                    .and_then(numeric_literals::EvaluatedConstant::encoding)
                    != Some(value.encoding.as_str())
            {
                return Err(identity(
                    id,
                    "constant operation record differs from its selected fields",
                ));
            }
            match selected.target {
                crate::source_state::trait_definition::StaticRecordTarget::Implementation(
                    implementation,
                ) => {
                    let checked = self.conformance_declaration(id, implementation)?;
                    debug_assert!(
                        checked,
                        "named_record_constant_value verified conformance declaration"
                    );
                }
                crate::source_state::trait_definition::StaticRecordTarget::BoundarySlotView {
                    slot,
                    ..
                } => {
                    let declaration = self
                        .typed
                        .trait_definition_by_symbol(slot)
                        .filter(|declaration| declaration.is_boundary)
                        .expect("named_record_constant_value verified boundary trait declaration");
                    self.claim_boundary_trait(id, declaration)?;
                }
            }
            return Ok(());
        }
        let carrier = self.value_type(id, constant.declared_type)?;
        if matches!(carrier, ValueType::Rigid(_)) {
            return Err(crate::reject(
                id,
                source,
                "a constant must have a closed copyable type, not an open type parameter",
            ));
        }
        if self.typed.stored_value_multiplicity(constant.declared_type)
            != language_core::Multiplicity::Unrestricted
        {
            return Err(crate::reject(
                id,
                source,
                "a constant's type must permit copying",
            ));
        }
        if constant.pending_target_observation && constant.evaluated_value.is_none() {
            self.deferred_scalar_constant(id, constant)?;
            return Ok(());
        }
        if let Ok(Some(bound)) = self.typed.named_bound_callable_selection(constant.symbol) {
            self.machine_value(id, &bound, source)?;
            return Ok(());
        }
        let value = match constant.evaluated_value.as_ref() {
            Some(numeric_literals::EvaluatedConstant::UndeterminedNaN(_)) => {
                return Err(refuse_at(
                    id,
                    Unserved::Declaration("constant with undetermined NaN payload"),
                ));
            }
            Some(numeric_literals::EvaluatedConstant::Encoded(encoding)) => {
                decode_declaration_value(encoding)
                    .ok_or_else(|| identity(id, "constant has no evaluated canonical value"))?
            }
            None => return Err(identity(id, "constant has no evaluated canonical value")),
        };
        if !self
            .typed
            .expression_table
            .expression_is_valid(constant.materialized_initializer)
        {
            return Err(identity(id, "constant has no materialized initializer"));
        }
        let initializer = if constant.evaluation_entry.is_valid() {
            let entry = self.verified_constant_entry(id, constant)?;
            // Root the initializer machine even when reached from a dependency
            // so construction proof checks run inside a real machine body.
            Some(self.machine(entry)?)
        } else {
            None
        };
        let materialized =
            self.expression(id, &[], constant.materialized_initializer, Some(carrier))?;
        // Lowered callable leaves become descriptors without source symbols, so
        // compare callable leaves directly against the typed materialization.
        if materialized.result != Some(carrier)
            || !self.constant_agrees(id, &value, &materialized, initializer)?
            || (selects_callable(&value)
                && !self.typed.canonical_const_materialization_matches(
                    constant.declared_type,
                    constant.materialized_initializer,
                    &value,
                ))
        {
            return Err(identity(
                id,
                "constant encoding and materialized carrier differ",
            ));
        }
        Ok(())
    }

    /// Checks leaf by leaf that `materialized` matches the canonical `value`
    /// (stripping `as +D` casts on domain-qualified leaves and matching record
    /// types, cases, and fields).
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
        // Unwrap `as +D` casts already checked by the cast reader.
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
                        IntegerValue::Signed(current) => value.to_i128() == Some(*current),
                        IntegerValue::Unsigned(current) => value.to_u128() == Some(*current),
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
            // Exact callable selection is checked in `subject_constant`.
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
        // Canonical values spell generic types with arguments (`Choice<u64>`);
        // those arguments are already checked against the declared type.
        let name = declaration.name.as_str();
        let spelled = type_name == name
            || (!declaration.type_parameters.is_empty()
                && type_name.strip_prefix(name).is_some_and(|arguments| {
                    arguments.starts_with('<') && arguments.ends_with('>')
                }));
        if !spelled {
            return Ok(false);
        }
        // Field domains are already checked by materialized `as +D` casts
        // (dependent_values.md). Authored `requires` clauses must be proved by
        // the rooted initializer machine body.
        if !row.requires.is_empty()
            && !declaration.requires_facts.is_empty()
            && initializer.is_none()
        {
            return Err(identity(
                id,
                "constant of data with requires needs its default-domain proof",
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
        DecodedCanonicalConstValue::StaticCallable { .. } => return true,
        DecodedCanonicalConstValue::Integer { .. }
        | DecodedCanonicalConstValue::Boolean(_)
        | DecodedCanonicalConstValue::Float { .. } => return false,
        DecodedCanonicalConstValue::Array { .. }
        | DecodedCanonicalConstValue::Record { .. }
        | DecodedCanonicalConstValue::Variant { .. } => {}
    }
    let mut inline = [value; 16];
    let mut inline_len = 1usize;
    let mut overflow: Vec<&DecodedCanonicalConstValue> = Vec::new();
    while let Some(current) = if let Some(item) = overflow.pop() {
        Some(item)
    } else if inline_len > 0 {
        inline_len -= 1;
        Some(inline[inline_len])
    } else {
        None
    } {
        match current {
            DecodedCanonicalConstValue::StaticCallable { .. } => return true,
            DecodedCanonicalConstValue::Array { values, .. } => {
                for item in values {
                    if inline_len < inline.len() {
                        inline[inline_len] = item;
                        inline_len += 1;
                    } else {
                        overflow.push(item);
                    }
                }
            }
            DecodedCanonicalConstValue::Record { fields, .. }
            | DecodedCanonicalConstValue::Variant { fields, .. } => {
                for (_, item) in fields {
                    if inline_len < inline.len() {
                        inline[inline_len] = item;
                        inline_len += 1;
                    } else {
                        overflow.push(item);
                    }
                }
            }
            DecodedCanonicalConstValue::Integer { .. }
            | DecodedCanonicalConstValue::Boolean(_)
            | DecodedCanonicalConstValue::Float { .. } => {}
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
    use crate::source_state::machine::Machine;
    use crate::source_state::name::Identifier;
    use crate::source_state::state::State;
    use crate::source_state::statement::{StatementNode, TableTransition, TransitionTargetNode};
    use crate::source_state::types::{TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode};
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use arena::Handle;
    use numeric_literals::EvaluatedConstant;
    use symbols::{BuiltinTypeAtom, SymbolHandle, SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    fn diag_id() -> MachineId {
        MachineId::new(1).unwrap()
    }

    fn base_trees() -> (TypedTrees, SymbolHandle, TypeReferenceHandle) {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = builder.insert_children(
            root,
            builtin_type_symbols()
                .into_iter()
                .chain([(SymbolKind::Const, SymbolNameRef::Static("ANSWER"))]),
        );
        let const_symbol = decls.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let bool_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Bool)
            .expect("bool builtin");
        let bool_type = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: bool_symbol,
            name: Identifier::generated("bool"),
        });
        (typed, const_symbol, bool_type)
    }

    fn bool_encoding(value: bool) -> EvaluatedConstant {
        let identity =
            application_identity::const_value::CanonicalConstIdentity::from_declaration_value(
                &DecodedCanonicalConstValue::Boolean(value),
            )
            .expect("canonical bool encoding");
        EvaluatedConstant::Encoded(identity.encoding)
    }

    fn attach_entry(
        typed: &mut TypedTrees,
        owner: SymbolHandle,
        return_type: TypeReferenceHandle,
        value: ExpressionHandle,
    ) -> Handle<Machine> {
        let machine_symbol = typed.symbols.insert_generated_root_from(
            owner,
            SymbolKind::Machine,
            "@constant-initializer<ANSWER>",
        );
        let state_symbol = typed
            .symbols
            .insert_generated_children(
                machine_symbol,
                [(SymbolKind::State, "@constant-initializer<ANSWER>")],
            )
            .start();
        let mut machine = Machine {
            symbol: machine_symbol,
            name: Identifier::generated("@constant-initializer<ANSWER>"),
            ..Default::default()
        };
        let mut state = State {
            symbol: state_symbol,
            name: machine.name.clone(),
            return_type,
            ..Default::default()
        };
        let target = typed
            .statement_table
            .insert_transition_target(TransitionTargetNode::Value(value));
        typed.statement_table.push_statement(
            &mut state.statement_nodes,
            StatementNode::Transition(TableTransition {
                target,
                ..Default::default()
            }),
        );
        typed.push_machine_state(&mut machine, state);
        typed
            .tables
            .machines
            .append_to_span(&mut typed.roots.machines, machine)
    }

    #[test]
    fn subject_constant_accepts_consistent_boolean_and_reports_corrupt_handoff_as_foreign_identity()
    {
        let (mut typed, const_symbol, bool_type) = base_trees();
        let true_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let false_expr = typed
            .expression_table
            .insert(ExpressionNode::Boolean(false));
        let valid = ConstDeclaration {
            symbol: const_symbol,
            declared_type: bool_type,
            evaluated_value: Some(bool_encoding(true)),
            materialized_initializer: true_expr,
            ..Default::default()
        };

        // Positive: matching encoding and materialized expression passes cleanly.
        {
            let mut program = Program::new(&typed, false);
            assert!(program.subject_constant(diag_id(), &valid).is_ok());
        }

        // Negative twins: broken producer handoffs report ForeignIdentity, not Unsupported.
        for (label, tampered, expected_detail) in [
            (
                "missing evaluated value",
                ConstDeclaration {
                    evaluated_value: None,
                    ..valid.clone()
                },
                "constant has no evaluated canonical value",
            ),
            (
                "malformed canonical encoding",
                ConstDeclaration {
                    evaluated_value: Some(EvaluatedConstant::Encoded("corrupt".to_owned())),
                    ..valid.clone()
                },
                "constant has no evaluated canonical value",
            ),
            (
                "missing materialized initializer",
                ConstDeclaration {
                    materialized_initializer: ExpressionHandle::invalid(),
                    ..valid.clone()
                },
                "constant has no materialized initializer",
            ),
            (
                "contradicting encoding and initializer",
                ConstDeclaration {
                    materialized_initializer: false_expr,
                    ..valid.clone()
                },
                "constant encoding and materialized carrier differ",
            ),
            (
                "stale evaluation entry handle",
                ConstDeclaration {
                    evaluation_entry: Handle::from_arena_index(99),
                    ..valid.clone()
                },
                "constant lost its retained initializer entry",
            ),
        ] {
            let mut program = Program::new(&typed, false);
            let refusal = program.subject_constant(diag_id(), &tampered).unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity, "{label}");
            assert_eq!(refusal.detail, expected_detail, "{label}");
        }

        // Tampered evaluation entry whose transition target diverges from evaluation_expression.
        let entry = attach_entry(&mut typed, const_symbol, bool_type, true_expr);
        let mismatched_entry = ConstDeclaration {
            evaluation_entry: entry,
            evaluation_expression: false_expr,
            ..valid
        };
        let mut program = Program::new(&typed, false);
        let refusal = program
            .subject_constant(diag_id(), &mismatched_entry)
            .unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refusal.detail,
            "constant initializer differs from its retained computation"
        );
    }

    #[test]
    fn subject_constant_rejects_rigid_type_parameter_and_keeps_undetermined_nan_unsupported() {
        let (mut typed, const_symbol, bool_type) = base_trees();
        let f64_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::F64)
            .expect("f64 builtin");
        let f64_type = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: f64_symbol,
            name: Identifier::generated("f64"),
        });
        let nan_expr = typed
            .expression_table
            .insert(ExpressionNode::UndeterminedNaN(FloatFormat::F64));
        let nan_const = ConstDeclaration {
            symbol: const_symbol,
            declared_type: f64_type,
            evaluated_value: Some(EvaluatedConstant::UndeterminedNaN(FloatFormat::F64)),
            materialized_initializer: nan_expr,
            ..Default::default()
        };
        {
            let mut program = Program::new(&typed, false);
            let refusal = program.subject_constant(diag_id(), &nan_const).unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::Unsupported);
            assert_eq!(
                refusal.detail,
                "declaration constant with undetermined NaN payload"
            );
        }

        // Open type parameter as a constant carrier is a language Violation at the initializer span.
        let type_param =
            typed
                .symbols
                .insert_generated_root_from(const_symbol, SymbolKind::TypeParameter, "T");
        let rigid_type = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: type_param,
            name: Identifier::generated("T"),
        });
        let span =
            source_text::SourceSpan::new(source_text::SourceId(0), source_text::Span::new(12, 24));
        let rigid_const = ConstDeclaration {
            symbol: const_symbol,
            declared_type: rigid_type,
            initializer_source_span: span,
            ..Default::default()
        };
        let mut program = Program::new(&typed, false);
        program.reading_schema = true;
        program.scope.push((
            type_param,
            ValueType::Rigid(terminal_check_tables::values::RigidType(1)),
        ));
        let refusal = program
            .subject_constant(diag_id(), &rigid_const)
            .unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::Violation);
        assert_eq!(refusal.source_span, Some(span));
        assert_eq!(
            refusal.detail,
            "a constant must have a closed copyable type, not an open type parameter"
        );
        let _ = bool_type;
    }

    #[test]
    fn deferred_scalar_constant_registers_plain_scalar_and_distinguishes_corrupt_vs_qualified() {
        let (mut typed, const_symbol, bool_type) = base_trees();
        let u64_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::U64)
            .expect("u64 builtin");
        let u64_type = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u64_symbol,
            name: Identifier::generated("u64"),
        });
        let constraints =
            typed
                .type_reference_table
                .insert_constraints([TypeConstraintNode::ArithmeticDomain(
                    numerics::arithmetic::ArithmeticDomain::Wrapping,
                )]);
        let wrapping_u64 = typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: u64_type,
                constraints,
            });
        let expr = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let plain_entry = attach_entry(&mut typed, const_symbol, bool_type, expr);
        let valid_deferred = ConstDeclaration {
            symbol: const_symbol,
            declared_type: bool_type,
            pending_target_observation: true,
            evaluated_value: None,
            evaluation_entry: plain_entry,
            evaluation_expression: expr,
            ..Default::default()
        };

        // Positive: plain deferred scalar constant registers and resolves cleanly.
        {
            let mut program = Program::new(&typed, false);
            let (app_id, scalar_type) = program
                .deferred_scalar_constant(diag_id(), &valid_deferred)
                .unwrap();
            assert_eq!(scalar_type, ScalarType::Boolean);
            assert_eq!(
                program.scalar_applications.scalar_type(app_id),
                Some(ScalarType::Boolean)
            );
            program.resolve_scalar_applications(diag_id()).unwrap();
            assert_eq!(
                program
                    .scalar_applications
                    .published()
                    .unwrap()
                    .declarations()
                    .len(),
                1
            );
        }

        // Negative: deferred constant with invalid evaluation entry is ForeignIdentity.
        {
            let broken = ConstDeclaration {
                evaluation_entry: Handle::invalid(),
                ..valid_deferred
            };
            let mut program = Program::new(&typed, false);
            let refusal = program
                .deferred_scalar_constant(diag_id(), &broken)
                .unwrap_err();
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            assert_eq!(
                refusal.detail,
                "constant lost its retained initializer entry"
            );
        }

        // Honest Unsupported: qualified deferred scalar constant is not yet supported in Psi.
        let qualified_entry = attach_entry(&mut typed, const_symbol, wrapping_u64, expr);
        let qualified_deferred = ConstDeclaration {
            symbol: const_symbol,
            declared_type: wrapping_u64,
            pending_target_observation: true,
            evaluated_value: None,
            evaluation_entry: qualified_entry,
            evaluation_expression: expr,
            ..Default::default()
        };
        let mut program = Program::new(&typed, false);
        let refusal = program
            .deferred_scalar_constant(diag_id(), &qualified_deferred)
            .unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert_eq!(
            refusal.detail,
            "declaration scalar evaluation has no unqualified scalar carrier"
        );
    }
}
