//! Declaration descriptions become ordinary values in the source compiler.
//! The selected declaration and its source stay explicit; no callable body is
//! instantiated, and these byte values grant no permission.

use crate::source_state::expression::{ExpressionHandle, TableCallExpression};
use crate::source_state::references::StaticArgumentCall;
use crate::source_state::reflection::construction::{
    SchemaQuery, construct_semantic_schema_graph_for_type,
};
use crate::source_state::types::TypeReferenceHandle;
use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
use semantic_vocabulary::{MachineId, StructuralTypeId};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};

use crate::read::{Program, places::literal_value_type, regions::Substitution};
use crate::{Expression, ExpressionKind, SourceOrigin, ValueType};

fn invalid(machine: MachineId, detail: impl Into<String>) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

fn unique_field_slot(
    fields: &[crate::body::RecordField],
    name: &str,
    machine: MachineId,
    missing: &'static str,
    duplicate: &'static str,
) -> Checked<(usize, ValueType)> {
    let mut matching = fields
        .iter()
        .enumerate()
        .filter(|(_, field)| field.identity == name);
    let (position, field) = matching.next().ok_or_else(|| invalid(machine, missing))?;
    if matching.next().is_some() {
        return Err(invalid(machine, duplicate));
    }
    Ok((position, field.value_type))
}

impl Program<'_> {
    fn parameter_description(
        &mut self,
        machine: MachineId,
        query: symbols::SymbolHandle,
        call: &TableCallExpression,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let fail = |detail| invalid(machine, detail);
        if !call.machine_arguments.is_empty() {
            return Err(fail("a parameter query accepts no static query arguments"));
        }
        let [operand] = self
            .typed
            .expression_table
            .expression_handles(call.arguments)
        else {
            return Err(fail(
                "a parameter query requires exactly one declaration path",
            ));
        };
        let selected = self
            .typed
            .declaration_operand_from_expression(*operand)
            .map_err(|reason| invalid(machine, reason))?;
        if selected.application.is_some()
            || selected.const_literal.is_some()
            || selected.evidence_projection.is_some()
            || selected.type_reference.is_valid()
        {
            return Err(fail(
                "a parameter query requires its exact formal declaration",
            ));
        }
        let author = StaticArgumentCall::Expression(ExpressionHandle::invalid(), call)
            .lexical_owner(self.typed);
        let description =
            crate::source_state::reflection::construction::parameter_description_identity(
                self.typed,
                selected.symbol,
                author,
            )
            .map_err(|reason| invalid(machine, reason))?;
        let (_, entry) = self.declaration(machine, query)?;
        let result_type = entry.return_type;
        let data = self
            .typed
            .closed_data_definition(result_type)
            .ok_or_else(|| fail("a parameter query lost its exact result declaration"))?;
        if self.typed.core_vocabulary(data.symbol)
            != Some(CoreVocabulary::Reflection(
                ReflectionDeclaration::ParameterInfo,
            ))
        {
            return Err(fail(
                "a parameter query lost its toolchain ParameterInfo result",
            ));
        }
        let (result, record, regions) = self.description_result(
            machine,
            result_type,
            expected,
            "a parameter description requires structured storage",
        )?;
        let byte_names = [
            "requirement_identity",
            "requirement_application",
            "parameter_identity",
            "qualified_type",
            "source_revision",
        ];
        let (byte_slots, pos_slot) = {
            let record_data = self.data_type(machine, record)?;
            let fields = record_data.fields();
            if fields.len() != 6 || !record_data.cases().is_empty() {
                return Err(fail(
                    "a parameter description has another result field roster",
                ));
            }
            let mut byte_slots = [(
                0usize,
                ValueType::plain(semantic_vocabulary::ScalarType::Boolean),
            ); 5];
            for (slot, name) in byte_slots.iter_mut().zip(byte_names) {
                *slot = unique_field_slot(
                    fields,
                    name,
                    machine,
                    "a parameter description lost a byte field",
                    "a parameter description repeats a byte field",
                )?;
            }
            let (position, pos_type) = unique_field_slot(
                fields,
                "declaration_position",
                machine,
                "a parameter description lost its position field",
                "a parameter description position has another declared type",
            )?;
            if !matches!(pos_type, ValueType::Scalar(semantic_vocabulary::ScalarType::Integer(integer), qualification)
                if integer.bits() == Some(64) && !integer.is_address()
                && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && qualification.is_none())
            {
                return Err(fail(
                    "a parameter description position has another declared type",
                ));
            }
            (byte_slots, (position, pos_type))
        };
        let mut values = Vec::with_capacity(6);
        for ((position, raw_type), bytes) in byte_slots.into_iter().zip([
            description.requirement_identity,
            description.requirement_application,
            description.parameter_identity,
            description.qualified_type,
            description.source_revision,
        ]) {
            let field_type = self.substitute(raw_type, &regions);
            values.push((
                position,
                self.byte_literal(machine, &bytes, Some(field_type), source)?,
            ));
        }
        values.push((
            pos_slot.0,
            Expression {
                call_context: None,
                kind: ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(
                    u128::from(description.declaration_position),
                )),
                result: Some(pos_slot.1),
                source,
            },
        ));
        values.sort_by_key(|(position, _)| *position);
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Record {
                mutable_omission: None,
                package_witnesses: Vec::new(),
                fields: values,
                erased: Vec::new(),
            },
            result: Some(result),
            source,
        })
    }

    fn description_result(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        expected: Option<ValueType>,
        not_structured: &'static str,
    ) -> Checked<(ValueType, StructuralTypeId, Substitution)> {
        // The generated fields point into immutable program data. Their
        // elided regions can be inferred just like a literal's, then each
        // field is formed at the selected record application.
        let written = self.local_type(machine, reference)?;
        let result = literal_value_type(written, expected);
        let ValueType::Record(record, _, regions) = result else {
            return Err(invalid(machine, not_structured));
        };
        let field_regions = self.field_regions(machine, record, regions)?;
        Ok((result, record, field_regions))
    }

    fn member_description(
        &mut self,
        machine: MachineId,
        query: symbols::SymbolHandle,
        description_kind: ReflectionDeclaration,
        call: &TableCallExpression,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use semantic_vocabulary::{IntegerValue, ScalarType};

        let fail = |detail| invalid(machine, detail);
        if !call.machine_arguments.is_empty() {
            return Err(fail("a member query accepts no static query arguments"));
        }
        let [operand] = self
            .typed
            .expression_table
            .expression_handles(call.arguments)
        else {
            return Err(fail("a member query requires exactly one declaration path"));
        };
        let operand = self
            .typed
            .declaration_operand_from_expression(*operand)
            .map_err(|reason| invalid(machine, reason))?;
        let author = StaticArgumentCall::Expression(ExpressionHandle::invalid(), call)
            .lexical_owner(self.typed);
        use crate::source_state::reflection::construction::{
            case_description_identity, field_description_identity,
        };
        let (bytes, position, stable_number, erased) = match description_kind {
            ReflectionDeclaration::CaseInfo => {
                let case = case_description_identity(self.typed, &operand, author)
                    .map_err(|reason| invalid(machine, reason))?;
                (
                    vec![
                        ("member_identity", case.member_identity),
                        ("owner_identity", case.owner_identity),
                        ("owner_application", case.owner_application),
                        ("name", case.name),
                    ],
                    case.declaration_position,
                    case.has_stable_number.then_some(case.stable_number),
                    None,
                )
            }
            ReflectionDeclaration::FieldInfo => {
                let field = field_description_identity(self.typed, &operand, author)
                    .map_err(|reason| invalid(machine, reason))?;
                (
                    vec![
                        ("member_identity", field.member_identity),
                        ("case_identity", field.case_identity),
                        ("owner_identity", field.owner_identity),
                        ("owner_application", field.owner_application),
                        ("name", field.name),
                        ("qualified_type", field.qualified_type),
                        ("source_revision", field.source_revision),
                    ],
                    field.declaration_position,
                    field.has_stable_number.then_some(field.stable_number),
                    Some(field.is_erased),
                )
            }
            _ => return Err(fail("unexpected declaration description kind")),
        };
        let (_, entry) = self.declaration(machine, query)?;
        let result_type = entry.return_type;
        let result = self
            .typed
            .closed_data_definition(result_type)
            .ok_or_else(|| fail("a member query lost its result declaration"))?;
        if self.typed.core_vocabulary(result.symbol)
            != Some(CoreVocabulary::Reflection(description_kind))
        {
            return Err(fail("a member query lost its toolchain description result"));
        }
        let (result, record, field_regions) = self.description_result(
            machine,
            result_type,
            expected,
            "a member description requires structured storage",
        )?;
        let expected_field_count = bytes.len() + 3 + usize::from(erased.is_some());
        let (byte_slots, scalar_slots) = {
            let record_data = self.data_type(machine, record)?;
            let fields = record_data.fields();
            if fields.len() != expected_field_count || !record_data.cases().is_empty() {
                return Err(fail("a member description has another result field roster"));
            }
            let mut byte_slots = Vec::with_capacity(bytes.len());
            for (name, _) in &bytes {
                byte_slots.push(unique_field_slot(
                    fields,
                    name,
                    machine,
                    "member description lost a byte field",
                    "member description repeats a byte field",
                )?);
            }
            let mut scalar_slots = Vec::with_capacity(3 + usize::from(erased.is_some()));
            for (name, is_integer) in [
                ("declaration_position", true),
                ("stable_number", true),
                ("has_stable_number", false),
            ]
            .into_iter()
            .chain(erased.map(|_| ("is_erased", false)))
            {
                let (position, field_type) = unique_field_slot(
                    fields,
                    name,
                    machine,
                    "member description lost a scalar field",
                    "member description repeats a scalar field",
                )?;
                let valid_type = if is_integer {
                    matches!(field_type, ValueType::Scalar(ScalarType::Integer(integer), qualification) if integer.bits() == Some(64) && !integer.is_address() && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && qualification.is_none())
                } else {
                    field_type
                        == ValueType::Scalar(ScalarType::Boolean, crate::body::Qualification::NONE)
                };
                if !valid_type {
                    return Err(fail("member description scalar has another declared type"));
                }
                scalar_slots.push((position, field_type));
            }
            (byte_slots, scalar_slots)
        };
        let mut values = Vec::with_capacity(expected_field_count);
        for ((position, raw_type), (_, bytes)) in byte_slots.into_iter().zip(bytes) {
            let field_type = self.substitute(raw_type, &field_regions);
            values.push((
                position,
                self.byte_literal(machine, &bytes, Some(field_type), source)?,
            ));
        }
        for ((position, field_type), kind) in scalar_slots.into_iter().zip(
            [
                ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(position))),
                ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(
                    stable_number.unwrap_or(0),
                ))),
                ExpressionKind::Boolean(stable_number.is_some()),
            ]
            .into_iter()
            .chain(erased.map(ExpressionKind::Boolean)),
        ) {
            values.push((
                position,
                Expression {
                    call_context: None,
                    kind,
                    result: Some(field_type),
                    source,
                },
            ));
        }
        values.sort_by_key(|(position, _)| *position);
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Record {
                mutable_omission: None,
                package_witnesses: Vec::new(),
                fields: values,
                erased: Vec::new(),
            },
            result: Some(result),
            source,
        })
    }

    fn schema_description(
        &mut self,
        machine: MachineId,
        query: symbols::SymbolHandle,
        call: &TableCallExpression,
        expected: Option<ValueType>,
        source: SourceOrigin,
        result_declaration: ReflectionDeclaration,
    ) -> Checked<Expression> {
        let fail = |detail| invalid(machine, detail);
        let application = StaticArgumentCall::Expression(ExpressionHandle::invalid(), call);
        let operands = self
            .typed
            .expression_table
            .expression_handles(call.arguments);
        let reference = match (
            result_declaration,
            operands,
            application.arguments(self.typed),
        ) {
            (ReflectionDeclaration::TypeSchema, [], [selected])
                if selected.const_literal.is_none()
                    && selected.evidence_projection.is_none()
                    && !selected
                        .application
                        .as_ref()
                        .is_some_and(|application| application.member.is_valid()) =>
            {
                selected.type_reference
            }
            (ReflectionDeclaration::FieldCollection, [operand], []) => {
                let crate::source_state::expression::ExpressionNode::TypeExpression(reference) =
                    self.typed.expression_table.expression(*operand)
                else {
                    return Err(fail(
                        "a fields query requires its selected type as its operand",
                    ));
                };
                *reference
            }
            _ => return Err(fail("schema reflection requires exactly one selected type")),
        };
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err(fail(
                "a schema query lost its exact selected type application",
            ));
        }
        let bytes = if self.rigid
            && !crate::source_state::domain::index_argument_is_closed_with_substitutions(
                self.typed,
                reference,
                &[],
            ) {
            Vec::new()
        } else {
            let graph = construct_semantic_schema_graph_for_type(
                self.typed,
                reference,
                SchemaQuery::Authored(application.lexical_owner(self.typed)),
            )
            .map_err(|reason| {
                if reason.contains("lexical author's scope")
                    || reason.contains("not public to a foreign package")
                    || reason.contains("cannot observe quotient")
                {
                    crate::reject(machine, source, reason)
                } else {
                    invalid(machine, reason)
                }
            })?;
            graph.runtime_image()
        };
        // Describing and forming this type select the same actual application.
        // This constructs no inhabitant and establishes no domain or layout
        // permission.
        self.value_type(machine, reference)?;
        let (_, entry) = self.declaration(machine, query)?;
        let result_type = entry.return_type;
        let result = self
            .typed
            .closed_data_definition(result_type)
            .ok_or_else(|| fail("a schema query lost its result declaration"))?;
        if self.typed.core_vocabulary(result.symbol)
            != Some(CoreVocabulary::Reflection(result_declaration))
        {
            return Err(fail("a schema query lost its toolchain result type"));
        }
        let (result, record, field_regions) = self.description_result(
            machine,
            result_type,
            expected,
            "a schema description requires structured storage",
        )?;
        let field_type = {
            let record_data = self.data_type(machine, record)?;
            let [field] = record_data.fields() else {
                return Err(fail("a schema result has another field list"));
            };
            if field.identity != "storage" || !record_data.cases().is_empty() {
                return Err(fail("a schema result lost its immutable byte storage"));
            }
            field.value_type
        };
        let value_type = self.substitute(field_type, &field_regions);
        let value = self.byte_literal(machine, &bytes, Some(value_type), source)?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Record {
                mutable_omission: None,
                package_witnesses: Vec::new(),
                fields: vec![(0, value)],
                erased: Vec::new(),
            },
            result: Some(result),
            source,
        })
    }

    pub(in crate::read) fn declaration_query(
        &mut self,
        machine: MachineId,
        call: &TableCallExpression,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let Some((declaration, query)) =
            crate::source_state::reflection::construction::selected_declaration_query(
                self.typed,
                call.target_symbol,
            )
        else {
            return Ok(None);
        };
        let fail = |detail| invalid(machine, detail);
        if call.receiver.is_valid()
            || !call.evidence_arguments.is_empty()
            || call.static_requirement_dispatch.is_some()
            || call.build_selection.is_valid()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.layout_query.is_some()
            || call.native_code_layout.is_some()
            || call.static_machine_parameter.is_valid()
            || call.requirement_application.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
        {
            return Err(fail(
                "declaration descriptions require their ordinary argument form and no other call feature",
            ));
        }
        self.direct_selection(
            machine,
            call.target_symbol,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        self.visible_to(machine, declaration)?;
        if matches!(
            query,
            ReflectionDeclaration::Schema | ReflectionDeclaration::Fields
        ) {
            let result = if query == ReflectionDeclaration::Schema {
                ReflectionDeclaration::TypeSchema
            } else {
                ReflectionDeclaration::FieldCollection
            };
            return self
                .schema_description(machine, declaration, call, expected, source, result)
                .map(Some);
        }
        if let Some(kind) = match query {
            ReflectionDeclaration::CaseOf => Some(ReflectionDeclaration::CaseInfo),
            ReflectionDeclaration::Field => Some(ReflectionDeclaration::FieldInfo),
            _ => None,
        } {
            return self
                .member_description(machine, declaration, kind, call, expected, source)
                .map(Some);
        }
        if query == ReflectionDeclaration::Parameter {
            return self
                .parameter_description(machine, declaration, call, expected, source)
                .map(Some);
        }
        if !call.machine_arguments.is_empty() {
            return Err(fail(
                "callable description accepts no static query arguments",
            ));
        }
        let [operand] = self
            .typed
            .expression_table
            .expression_handles(call.arguments)
        else {
            return Err(fail(
                "callable description requires exactly one declaration path",
            ));
        };
        let selected = self
            .typed
            .declaration_operand_from_expression(*operand)
            .map_err(|reason| invalid(machine, reason))?;
        let author = StaticArgumentCall::Expression(ExpressionHandle::invalid(), call)
            .lexical_owner(self.typed);
        let author_span = self
            .typed
            .symbols
            .symbol_provenance_source_span(author)
            .ok_or_else(|| fail("callable description requires its retained lexical author"))?;
        if !selected.symbol.is_valid()
            || !self
                .typed
                .symbols
                .source_reference_may_select_symbol(author_span, selected.symbol)
        {
            return Err(fail(
                "callable description is outside its author's declaration scope",
            ));
        }
        let (requirement, identities) =
            crate::source_state::reflection::construction::callable_description_identity(
                self.typed, &selected, author,
            )
            .map_err(|reason| invalid(machine, reason))?;
        let (_, entry) = self.declaration(machine, declaration)?;
        let result_type = entry.return_type;
        let data = self
            .typed
            .closed_data_definition(result_type)
            .ok_or_else(|| fail("callable description has no exact result declaration"))?;
        if self.typed.core_vocabulary(data.symbol)
            != Some(CoreVocabulary::Reflection(
                ReflectionDeclaration::CallableInfo,
            ))
        {
            return Err(fail(
                "callable description lost its toolchain result vocabulary",
            ));
        }
        let (result, record, field_regions) = self.description_result(
            machine,
            result_type,
            expected,
            "callable description result is not structured storage",
        )?;
        let alternative = if requirement {
            "Requirement"
        } else {
            "Machine"
        };
        let (case_index, field_slots) = {
            let record_data = self.data_type(machine, record)?;
            let mut cases = record_data
                .cases()
                .iter()
                .enumerate()
                .filter(|(_, case)| case.identity == alternative);
            let (case_index, case) = cases
                .next()
                .ok_or_else(|| fail("callable description lost its result alternative"))?;
            if cases.next().is_some() {
                return Err(fail("callable description repeats its result alternative"));
            }
            let mut field_slots = [(
                0usize,
                ValueType::plain(semantic_vocabulary::ScalarType::Boolean),
            ); 3];
            for (slot, name) in field_slots.iter_mut().zip([
                "declaration_identity",
                "callable_identity",
                "source_revision",
            ]) {
                *slot = unique_field_slot(
                    &case.fields,
                    name,
                    machine,
                    "callable description lost an identity field",
                    "callable description repeats an identity field",
                )?;
            }
            if field_slots.len() != case.fields.len() {
                return Err(fail("callable description result has an unexpected field"));
            }
            (case_index, field_slots)
        };
        let mut fields = Vec::with_capacity(field_slots.len());
        for ((position, raw_type), bytes) in field_slots.into_iter().zip(identities) {
            let field_type = self.substitute(raw_type, &field_regions);
            fields.push((
                position,
                self.byte_literal(machine, &bytes, Some(field_type), source)?,
            ));
        }
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::Case {
                mutable_omission: None,
                case: case_index,
                fields,
                erased: Vec::new(),
            },
            result: Some(result),
            source,
        }))
    }
}
