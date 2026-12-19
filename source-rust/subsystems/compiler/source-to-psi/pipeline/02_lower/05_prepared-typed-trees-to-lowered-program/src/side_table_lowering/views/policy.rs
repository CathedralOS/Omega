// Recognizes closed, target-independent `FixedLayout` and `AccessPolicy` plans
// with explicit per-slot assignments, rejecting control flow, target queries,
// and partial or duplicate slot rosters.
use super::*;
use access_admission::{AccessFields, ValidatedPlacement};
use access_vocabulary::{
    AccessExposure, BoundaryReach, ExternalRead, FieldAccess, StablePermissions,
};
use layout_plans::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::ConformanceMember;
use syntax_trees::statement::{StatementHandle, StatementNode, TransitionTargetNode};

pub(super) fn width(field: &RecordField) -> Option<u8> {
    scalar_width(field.value_type)
}

fn scalar_width(value_type: ValueType) -> Option<u8> {
    let ValueType::Scalar(scalar, qualification) = value_type else {
        return None;
    };
    if qualification != crate::body::Qualification::NONE {
        return None;
    }
    terminal_semantics::reference_storage_byte_width(scalar)
}

pub(super) fn layout_value_type(
    context: &SideTableContext<'_>,
    value_type: ValueType,
) -> Option<(u64, u64)> {
    if let Some(bytes) = scalar_width(value_type) {
        return Some((u64::from(bytes), u64::from(bytes)));
    }
    let ValueType::Record(owner, qualification, _) = value_type else {
        return None;
    };
    let record = context.records.get(owner)?;
    if qualification != crate::body::Qualification::NONE || record.authored_layout.is_some() {
        return None;
    }
    match &record.shape {
        StorageShape::Record(fields) => {
            let mut bytes = 0u64;
            let mut alignment = 1;
            for member in fields {
                let size = u64::from(width(member)?);
                if !bytes.is_multiple_of(size) {
                    return None;
                }
                alignment = alignment.max(size);
                bytes = bytes.checked_add(size)?;
            }
            (bytes > 0 && bytes.is_multiple_of(alignment)).then_some((bytes, alignment))
        }
        StorageShape::PrimitiveScalar {
            scalar_type,
            qualification,
        } => {
            if *qualification != crate::body::Qualification::NONE {
                return None;
            }
            let bytes = u64::from(terminal_semantics::reference_storage_byte_width(
                *scalar_type,
            )?);
            Some((bytes, bytes))
        }
        StorageShape::FixedArray {
            element,
            qualification,
            length,
        } => {
            if *qualification != crate::body::Qualification::NONE {
                return None;
            }
            let terminal_psi::ArrayExtent::Literal(len) = *length else {
                return None;
            };
            let (elem_bytes, elem_align) = layout_value_type(context, ValueType::record(*element))?;
            let total = elem_bytes.checked_mul(len)?;
            (total > 0 && total.is_multiple_of(elem_align)).then_some((total, elem_align))
        }
        _ => None,
    }
}

// A flat record of scalar leaves or fixed scalar array has a target-independent
// layout when each offset and the total width already meet natural alignment.
pub(super) fn layout(context: &SideTableContext<'_>, field: &RecordField) -> Option<(u64, u64)> {
    layout_value_type(context, field.value_type)
}

pub(super) fn leaf_layout(
    context: &SideTableContext<'_>,
    field: &RecordField,
) -> Option<(u64, u64)> {
    if let ValueType::Record(owner, qualification, _) = field.value_type
        && qualification == crate::body::Qualification::NONE
        && let Some(record) = context.records.get(owner)
        && let StorageShape::FixedArray { element, .. } = &record.shape
    {
        return layout_value_type(context, ValueType::record(*element));
    }
    layout(context, field)
}

struct Plan<'a, 'ctx>(&'a SideTableContext<'ctx>);

/// Only an unchanged fresh plan is issuance-only. A plan with accessor
/// edits needs full placement and permission validation.
pub(in crate::side_table_lowering) fn issuer_plan(
    context: &SideTableContext<'_>,
    policy: &syntax_trees::expression::StaticMachineArgument,
) -> Option<super::super::access::Issuance> {
    let plan = policy_plan(context, policy)?;
    (plan.readers.is_empty()
        && plan.writers.is_empty()
        && plan.observations.is_empty()
        && !plan.has_field_entries)
        .then_some(plan.issuance)
}

/// Recognize an issuance + reader/writer `AccessPolicy` plan without `observe`.
pub(in crate::side_table_lowering) fn policy_plan(
    context: &SideTableContext<'_>,
    policy: &syntax_trees::expression::StaticMachineArgument,
) -> Option<super::super::access::AccessPolicyPlan> {
    let [alias] = policy.path.as_ref() else {
        return None;
    };
    policy.application.is_none().then_some(())?;
    Plan(context).policy_plan(alias)
}

impl<'ctx> Plan<'_, 'ctx> {
    fn region(
        &self,
        value: ExpressionHandle,
        parameter: &str,
    ) -> Option<super::super::access::PolicyRegion> {
        use super::super::access::PolicyRegion;
        if self.local(value, parameter).is_some() {
            return Some(PolicyRegion::Subject);
        }
        if let Some([schema]) = self.fields(value, "AccessRegion::Subject", ["schema"]) {
            self.local(schema, parameter)?;
            return Some(PolicyRegion::Subject);
        }
        let [field_arg] = self.arguments(value, REFLECT, "field")? else {
            return None;
        };
        let path = self.name(*field_arg)?;
        let syntax = self.0.syntax;
        let (owner, field) = match path {
            [owner, member] => (owner.as_str(syntax), member.as_str(syntax)),
            [owner, case_name, member] => {
                return Some(PolicyRegion::Field {
                    owner: owner.as_str(syntax).to_owned(),
                    field: format!("{}::{}", case_name.as_str(syntax), member.as_str(syntax)),
                });
            }
            [qualified] => qualified.as_str(syntax).split_once("::")?,
            _ => return None,
        };
        Some(PolicyRegion::Field {
            owner: owner.to_owned(),
            field: field.to_owned(),
        })
    }

    fn parse_exposure(&self, exposure: ExpressionHandle) -> Option<AccessExposure> {
        if self.variant(exposure, "Exposure", "Exported").is_some() {
            Some(AccessExposure::Exported)
        } else if self
            .variant(exposure, "Exposure", "BindingPrivate")
            .is_some()
        {
            Some(AccessExposure::BindingPrivate)
        } else {
            None
        }
    }

    fn observation_demand(
        &self,
        permissions: ExpressionHandle,
    ) -> Option<Option<(access_vocabulary::ObservationDemand, AccessExposure)>> {
        if self
            .variant(permissions, "FieldAccess", "Inaccessible")
            .is_some()
        {
            return Some(None);
        }
        if let Some([read, take, write, swap, exposure]) = self.fields(
            permissions,
            "FieldAccess::Stable",
            ["read", "take", "write", "swap", "exposure"],
        ) {
            let exposure = self.parse_exposure(exposure)?;
            return Some(Some((
                access_vocabulary::ObservationDemand::Stable {
                    read: self.boolean(read)?,
                    take: self.boolean(take)?,
                    write: self.boolean(write)?,
                    swap: self.boolean(swap)?,
                },
                exposure,
            )));
        }
        if let Some([read, write, exposure]) = self.fields(
            permissions,
            "FieldAccess::External",
            ["read", "write", "exposure"],
        ) {
            let exposure = self.parse_exposure(exposure)?;
            let read = if self.variant(read, "ExternalRead", "None").is_some() {
                ExternalRead::None
            } else if self.variant(read, "ExternalRead", "Read").is_some() {
                ExternalRead::Read
            } else if self.variant(read, "ExternalRead", "Take").is_some() {
                ExternalRead::Take
            } else {
                return None;
            };
            return Some(Some((
                access_vocabulary::ObservationDemand::External {
                    read,
                    write: self.boolean(write)?,
                },
                exposure,
            )));
        }
        None
    }

    fn policy_plan(&self, alias: &Identifier) -> Option<super::super::access::AccessPolicyPlan> {
        use super::super::access::{AccessPolicyPlan, Issuance};
        use language_core::ReferenceAccess;
        let syntax = self.0.syntax;
        let (parameter, statements) = self.body(alias, "AccessPolicy", "")?;
        let mut readers = Vec::new();
        let mut writers = Vec::new();
        let mut observations = Vec::new();
        let mut has_field_entries = false;
        let value = match statements {
            [result] => self.result(*result)?,
            [binding, rules @ .., result] => {
                let StatementNode::LocalData(plan) = syntax.statements.statement(*binding) else {
                    return None;
                };
                let plan_name = plan.name.as_str(syntax);
                self.local(self.result(*result)?, plan_name)?;
                if !rules.is_empty() && !plan.is_mutable {
                    return None;
                }
                for &statement in rules {
                    match syntax.statements.statement(statement) {
                        StatementNode::Call(call) => {
                            if let Some(args) = self.arguments(call.expression, ACCESS, "observe") {
                                let [target, region_expr, permissions] = args else {
                                    return None;
                                };
                                self.borrow(*target, ReferenceAccess::Mutable, plan_name)?;
                                let region = self.region(*region_expr, parameter)?;
                                let demand = self.observation_demand(*permissions)?;
                                observations.push((region, demand));
                                continue;
                            }
                            let (is_writer, args) = if let Some(args) =
                                self.arguments(call.expression, ACCESS, "allow_writers")
                            {
                                (true, args)
                            } else {
                                let args =
                                    self.arguments(call.expression, ACCESS, "allow_readers")?;
                                (false, args)
                            };
                            let [target, region_expr, callers_expr] = args else {
                                return None;
                            };
                            self.borrow(*target, ReferenceAccess::Mutable, plan_name)?;
                            let region = self.region(*region_expr, parameter)?;
                            let ExpressionNode::ArrayLiteral(elements) =
                                self.node(*callers_expr)?
                            else {
                                return None;
                            };
                            let callers = syntax.expressions.expression_handles(*elements).to_vec();
                            if is_writer {
                                writers.push((region, callers));
                            } else {
                                readers.push((region, callers));
                            }
                        }
                        StatementNode::Assignment(assign) => {
                            let is_schema_assign =
                                matches!(
                                    self.node(assign.target),
                                    Some(ExpressionNode::Member(member))
                                        if self.local(member.receiver, plan_name).is_some()
                                            && member.member.as_str(syntax) == "schema"
                                ) && self.local(assign.value, parameter).is_some();
                            if is_schema_assign {
                                continue;
                            }
                            let is_plan_field_entry = match self.node(assign.target) {
                                Some(ExpressionNode::Indexed(indexed)) => {
                                    matches!(
                                        self.node(indexed.collection),
                                        Some(ExpressionNode::Member(member))
                                            if self.local(member.receiver, plan_name).is_some()
                                                && member.member.as_str(syntax) == "fields"
                                    )
                                }
                                Some(ExpressionNode::Member(member)) => {
                                    self.local(member.receiver, plan_name).is_some()
                                        && member.member.as_str(syntax) == "field_count"
                                }
                                _ => false,
                            };
                            if !is_plan_field_entry {
                                return None;
                            }
                            has_field_entries = true;
                        }
                        _ => return None,
                    }
                }
                plan.initial_value
            }
            _ => return None,
        };
        let parse_issuance = |issuance_expr: ExpressionHandle| -> Option<Issuance> {
            if self
                .variant(issuance_expr, "Issuance", "Unrestricted")
                .is_some()
            {
                Some(Issuance::Unrestricted)
            } else {
                let [routes] = self.fields(issuance_expr, "Issuance::Only", ["routes"])?;
                let ExpressionNode::ArrayLiteral(elements) = self.node(routes)? else {
                    return None;
                };
                Some(Issuance::Only(
                    syntax.expressions.expression_handles(*elements).to_vec(),
                ))
            }
        };
        let issuance = if !value.is_valid() {
            Issuance::Only(Vec::new())
        } else if let Some(ExpressionNode::StructLiteral(lit)) = self.node(value) {
            let mut saw_schema = false;
            let mut explicit_issuance = None;
            for field in syntax.expressions.struct_fields(lit.fields) {
                match field.name.as_str(syntax) {
                    "schema" => {
                        self.local(field.value, parameter)?;
                        saw_schema = true;
                    }
                    "issuance" => explicit_issuance = Some(field.value),
                    _ => return None,
                }
            }
            if !saw_schema {
                return None;
            }
            match explicit_issuance {
                Some(expr) => parse_issuance(expr)?,
                None => Issuance::Only(Vec::new()),
            }
        } else {
            let [schema, issuance_expr] = self.arguments(value, ACCESS, "new_plan")? else {
                return None;
            };
            self.borrow(*schema, ReferenceAccess::Shared, parameter)?;
            parse_issuance(*issuance_expr)?
        };
        Some(AccessPolicyPlan {
            issuance,
            readers,
            writers,
            observations,
            has_field_entries,
        })
    }

    // @Volatile: must stay byte-for-byte identical to the unnamed-slot record
    // case of `normalized_schema_report_fingerprint` (`omega.schema.v2`).
    fn schema_fingerprint(
        &self,
        alias: &Identifier,
        schema: &str,
        fields: &[RecordField],
    ) -> Option<u64> {
        let syntax = self.0.syntax;
        let mut candidates = syntax.root_items().filter_map(|item| match item {
            Item::Data(data)
                if data.name.as_str(syntax) == schema
                    && data.name.source_span().source_id == alias.source_span().source_id =>
            {
                Some(data)
            }
            _ => None,
        });
        let data = candidates.next()?;
        let members = syntax.items.data_members(data.members);
        if members.len() != fields.len()
            || candidates.next().is_some()
            || !data.type_parameters.is_empty()
            || !data.requires_facts.is_empty()
        {
            return None;
        }
        let mut hash = wire::fnv1a::Fnv1a::new();
        hash.bytes(b"omega.schema.v2");
        hash.u64(fields.len() as u64);
        for (index, (member, field)) in members.iter().zip(fields).enumerate() {
            let syntax_trees::item::DataMember::Field(declaration) = member else {
                return None;
            };
            if declaration.identity.is_some()
                || declaration.name.as_str(syntax) != field.identity
                || declaration.relevance != language_core::BindingRelevance::Relevant
            {
                return None;
            }
            hash.byte(0);
            hash.u64(index as u64);
            hash.string_framed(&field.identity);
            hash.byte(0);
            hash.string_framed(
                &self
                    .0
                    .format_schema_type_reference(declaration.type_reference),
            );
        }
        hash.u64(0);
        hash.u64(0);
        Some(hash.finish().max(1))
    }
    fn body(
        &self,
        alias: &Identifier,
        kind: &str,
        schema: &str,
    ) -> Option<(&'ctx str, &'ctx [StatementHandle])> {
        let syntax = self.0.syntax;
        let items = &syntax.items;
        let mut conformances = syntax.root_items().filter_map(|item| match item {
            Item::Conformance(item)
                if item.alias.as_ref().is_some_and(|name| {
                    name.source_span().source_id == alias.source_span().source_id
                        && name.as_str(syntax) == alias.as_str(syntax)
                }) =>
            {
                Some(item)
            }
            _ => None,
        });
        let item = conformances.next()?;
        if conformances.next().is_some()
            || !item.type_parameters.is_empty()
            || !library_member(self.0, std::slice::from_ref(&item.trait_name), LAYOUT, kind)
        {
            return None;
        }
        match syntax
            .type_references
            .type_reference_handles(item.trait_arguments)
        {
            [argument]
                if kind == "Layout" && self.0.format_schema_type_reference(*argument) == schema => {
            }
            [] if kind == "AccessPolicy" => {}
            _ => return None,
        }
        let [ConformanceMember::Machine(machine)] = items.conformance_members(item.members) else {
            return None;
        };
        let [state] = items.state_handles(machine.states) else {
            return None;
        };
        let state = items.state(*state);
        if machine.name.as_str(syntax) != "plan"
            || !machine.contracts.is_empty()
            || !state.contracts.is_empty()
            || !machine.type_parameters.is_empty()
        {
            return None;
        }
        let parameters = items.state_parameters(state.parameters);
        let named = |reference: TypeReferenceHandle, module: &[&str], name: &str| {
            reference.is_valid()
                && matches!(syntax.type_references.type_reference(reference),
                TypeReferenceNode::Named(identifier) if library_member(self.0,std::slice::from_ref(identifier),module,name))
        };
        let valid = match parameters {
            [parameter, target] if kind == "Layout" => {
                named(
                    items.state_parameter(*parameter).type_reference,
                    LAYOUT,
                    "Schema",
                ) && named(
                    items.state_parameter(*target).type_reference,
                    LAYOUT,
                    "LayoutTarget",
                ) && named(state.return_type, LAYOUT, "LayoutPlan")
            }
            [parameter] if kind == "AccessPolicy" => {
                named(
                    items.state_parameter(*parameter).type_reference,
                    REFLECT,
                    "TypeSchema",
                ) && named(state.return_type, LAYOUT, "AccessPlan")
            }
            _ => false,
        };
        if !valid {
            return None;
        }
        Some((
            items.state_parameter(parameters[0]).name.as_str(syntax),
            items.statements(state.statements),
        ))
    }
    fn node(&self, value: ExpressionHandle) -> Option<&'ctx ExpressionNode> {
        value
            .is_valid()
            .then(|| self.0.syntax.expressions.expression(value))
    }
    fn result(&self, statement: StatementHandle) -> Option<ExpressionHandle> {
        let statements = &self.0.syntax.statements;
        match statements.statement(statement) {
            StatementNode::Expression(value) => Some(*value),
            StatementNode::Transition(transition) => {
                match statements.transition_target(transition.target) {
                    TransitionTargetNode::Value(value) => Some(*value),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn name(&self, value: ExpressionHandle) -> Option<&'ctx [Identifier]> {
        let ExpressionNode::Name {
            members,
            application: None,
        } = self.node(value)?
        else {
            return None;
        };
        Some(self.0.syntax.expressions.identifier_path_members(*members))
    }
    fn local(&self, value: ExpressionHandle, expected: &str) -> Option<()> {
        let [name] = self.name(value)? else {
            return None;
        };
        (name.as_str(self.0.syntax) == expected).then_some(())
    }
    fn integer(&self, value: ExpressionHandle) -> Option<u64> {
        let ExpressionNode::Integer(number) = self.node(value)? else {
            return None;
        };
        number.value_u64()
    }
    fn boolean(&self, value: ExpressionHandle) -> Option<bool> {
        let ExpressionNode::Boolean(boolean) = self.node(value)? else {
            return None;
        };
        Some(*boolean)
    }
    fn fields<const COUNT: usize>(
        &self,
        value: ExpressionHandle,
        constructor: &str,
        names: [&str; COUNT],
    ) -> Option<[ExpressionHandle; COUNT]> {
        let ExpressionNode::StructLiteral(literal) = self.node(value)? else {
            return None;
        };
        if !library_member(
            self.0,
            std::slice::from_ref(&literal.constructor_name),
            LAYOUT,
            constructor,
        ) || literal.zero_omitted_fields
        {
            return None;
        }
        let fields = self.0.syntax.expressions.struct_fields(literal.fields);
        if fields.len() != COUNT {
            return None;
        }
        let mut values = [ExpressionHandle::default(); COUNT];
        for (value, name) in values.iter_mut().zip(names) {
            *value = fields
                .iter()
                .find(|field| field.name.as_str(self.0.syntax) == name)?
                .value;
        }
        Some(values)
    }
    fn arguments(
        &self,
        value: ExpressionHandle,
        module: &[&str],
        member: &str,
    ) -> Option<&'ctx [ExpressionHandle]> {
        let ExpressionNode::Call(call) = self.node(value)? else {
            return None;
        };
        if !library_member(self.0, self.name(call.callee)?, module, member)
            || !call.machine_arguments.is_empty()
        {
            return None;
        }
        Some(self.0.syntax.expressions.expression_handles(call.arguments))
    }
    fn borrow(
        &self,
        value: ExpressionHandle,
        access: language_core::ReferenceAccess,
        name: &str,
    ) -> Option<()> {
        let ExpressionNode::Borrow(borrow) = self.node(value)? else {
            return None;
        };
        (access == borrow.access).then_some(())?;
        self.local(borrow.target, name)
    }
    fn variant(&self, value: ExpressionHandle, owner: &str, case: &str) -> Option<()> {
        let path = self.name(value)?;
        let (last, base) = path.split_last()?;
        (last.as_str(self.0.syntax) == case && library_member(self.0, base, LAYOUT, owner))
            .then_some(())
    }
    fn layout(
        &self,
        alias: &Identifier,
        schema: &str,
        fields: &[RecordField],
    ) -> Option<LayoutPlanReport> {
        let syntax = self.0.syntax;
        let (parameter, [local, assignments @ .., result]) = self.body(alias, "Layout", schema)?
        else {
            return None;
        };
        let StatementNode::LocalData(array) = syntax.statements.statement(*local) else {
            return None;
        };
        if !array.is_mutable
            || array.initial_value.is_valid()
            || assignments.len() != fields.len()
            || fields.is_empty()
        {
            return None;
        }
        let array_name = array.name.as_str(syntax);
        if !array.type_reference.is_valid() {
            return None;
        }
        let TypeReferenceNode::FixedArray {
            element_type,
            length: syntax_trees::types::FixedArrayLength::Literal(capacity),
        } = syntax.type_references.type_reference(array.type_reference)
        else {
            return None;
        };
        let TypeReferenceNode::Named(element) =
            syntax.type_references.type_reference(*element_type)
        else {
            return None;
        };
        // `FixedLayout` plans allocate a fixed 64-entry `FieldEntry` scratch array.
        if *capacity != 64
            || *capacity < fields.len()
            || !library_member(self.0, std::slice::from_ref(element), LAYOUT, "FieldEntry")
        {
            return None;
        }
        let [entries, count, size, dynamic, align] = self.fields(
            self.result(*result)?,
            "LayoutPlan",
            [
                "entries",
                "entry_count",
                "size_fixed",
                "size_is_dynamic",
                "align",
            ],
        )?;
        self.local(entries, array_name)?;
        let size = self.integer(size)?;
        let align = self.integer(align)?;
        if !align.is_power_of_two()
            || !size.is_multiple_of(align)
            || self.boolean(dynamic)?
            || self.integer(count)? != fields.len() as u64
        {
            return None;
        }
        let mut offsets = Vec::new();
        let mut placed_ranges: Vec<(u64, u64)> = Vec::new();
        let mut entries = Vec::new();
        for (slot, (&statement, field)) in assignments.iter().zip(fields).enumerate() {
            let StatementNode::Assignment(assignment) = syntax.statements.statement(statement)
            else {
                return None;
            };
            let ExpressionNode::Indexed(target) = self.node(assignment.target)? else {
                return None;
            };
            self.local(target.collection, array_name)?;
            let [key, representation] =
                self.fields(assignment.value, "FieldEntry", ["key", "representation"])?;
            let ExpressionNode::Member(key) = self.node(key)? else {
                return None;
            };
            let ExpressionNode::Indexed(source) = self.node(key.receiver)? else {
                return None;
            };
            let ExpressionNode::Member(collection) = self.node(source.collection)? else {
                return None;
            };
            self.local(collection.receiver, parameter)?;
            if key.member.as_str(syntax) != "key"
                || collection.member.as_str(syntax) != "fields"
                || self.integer(source.index)? != slot as u64
                || self.integer(target.index)? != slot as u64
            {
                return None;
            }
            let [offset] = self.fields(representation, "FieldPlan::At", ["offset"])?;
            let offset = self.integer(offset)?;
            let (width, alignment) = layout(self.0, field)?;
            let field_end = offset.checked_add(width)?;
            if !offset.is_multiple_of(alignment)
                || align < alignment
                || field_end > size
                || placed_ranges
                    .iter()
                    .any(|&(start, end)| offset < end && field_end > start)
            {
                return None;
            }
            placed_ranges.push((offset, field_end));
            offsets.push(offset);
            entries.push(LayoutFieldEntryReport {
                field: field.identity.clone(),
                member_identity: None,
                placement: LayoutPlacementReport::At { offset },
            });
        }
        Some(LayoutPlanReport {
            schema_report_fingerprint: self.schema_fingerprint(alias, schema, fields)?,
            entries,
            offsets: Some(offsets),
            size: Some(size),
            align,
        })
    }
    fn access(
        &self,
        alias: &Identifier,
        schema: &str,
        fields: &[RecordField],
        report: &LayoutPlanReport,
    ) -> Option<AccessFields> {
        use language_core::ReferenceAccess;
        let syntax = self.0.syntax;
        let (parameter, [local, observations @ .., result]) =
            self.body(alias, "AccessPolicy", schema)?
        else {
            return None;
        };
        let StatementNode::LocalData(plan) = syntax.statements.statement(*local) else {
            return None;
        };
        let name = plan.name.as_str(syntax);
        // AccessPlan stores at most 32 observations, even for a larger schema.
        if observations.len() > fields.len() || observations.len() > 32 || !plan.is_mutable {
            return None;
        }
        let [source, issuance] = self.arguments(plan.initial_value, ACCESS, "new_plan")? else {
            return None;
        };
        self.borrow(*source, ReferenceAccess::Shared, parameter)?;
        self.variant(*issuance, "Issuance", "Unrestricted")?;
        self.local(self.result(*result)?, name)?;
        let mut access = AccessFields::inaccessible(report).ok()?;
        let mut seen = vec![false; fields.len()];
        for &statement in observations {
            let StatementNode::Call(call) = syntax.statements.statement(statement) else {
                return None;
            };
            let [target, key, permissions] = self.arguments(call.expression, ACCESS, "observe")?
            else {
                return None;
            };
            self.borrow(*target, ReferenceAccess::Mutable, name)?;
            let [field] = self.arguments(*key, REFLECT, "field")? else {
                return None;
            };
            let (owner_name, member_name) = match self.name(*field)? {
                [owner, member] => (owner.as_str(syntax), member.as_str(syntax)),
                [qualified] => qualified.as_str(syntax).split_once("::")?,
                _ => return None,
            };
            if owner_name != schema {
                return None;
            }
            let slot = fields
                .iter()
                .position(|field| field.identity == member_name)?;
            if std::mem::replace(&mut seen[slot], true) {
                return None;
            }
            let (byte_length, byte_alignment) = layout(self.0, &fields[slot])?;
            let is_fixed_array = matches!(
                fields[slot].value_type,
                ValueType::Record(owner, ..)
                    if matches!(
                        self.0.records.get(owner).map(|r| &r.shape),
                        Some(StorageShape::FixedArray { .. })
                    )
            );
            let structural = matches!(fields[slot].value_type, ValueType::Record(..));
            let transfer_bytes = if is_fixed_array {
                let (leaf_bytes, leaf_align) = leaf_layout(self.0, &fields[slot])?;
                let element_is_scalar = match fields[slot].value_type {
                    ValueType::Record(owner, ..) => matches!(
                        self.0.records.get(owner).map(|r| &r.shape),
                        Some(StorageShape::FixedArray { element, .. })
                            if matches!(
                                self.0.records.get(*element).map(|e| &e.shape),
                                Some(StorageShape::PrimitiveScalar { .. })
                            )
                    ),
                    _ => false,
                };
                if element_is_scalar {
                    leaf_bytes
                } else {
                    leaf_align.min(8)
                }
            } else if structural {
                byte_alignment.min(8)
            } else {
                byte_length
            };
            let transfer_width_bits = u16::try_from(transfer_bytes.checked_mul(8)?).ok()?;
            let field_access = if self
                .variant(*permissions, "FieldAccess", "Inaccessible")
                .is_some()
            {
                FieldAccess::Inaccessible
            } else if let Some([read, take, write, swap, exposure]) = self.fields(
                *permissions,
                "FieldAccess::Stable",
                ["read", "take", "write", "swap", "exposure"],
            ) {
                let exposure = self.parse_exposure(exposure)?;
                let operations = StablePermissions {
                    read: self.boolean(read)?,
                    take: self.boolean(take)?,
                    write: self.boolean(write)?,
                    swap: self.boolean(swap)?,
                };
                if structural {
                    FieldAccess::Region {
                        byte_length,
                        byte_alignment,
                        transfer_width_bits,
                        observation: access_vocabulary::ObservationModel::Stable,
                        permissions: operations.into(),
                        exposure,
                    }
                } else {
                    FieldAccess::Stable {
                        transfer_width_bits,
                        operations,
                        exposure,
                    }
                }
            } else if let Some([read, write, exposure]) = self.fields(
                *permissions,
                "FieldAccess::External",
                ["read", "write", "exposure"],
            ) {
                if structural && !is_fixed_array {
                    return None;
                }
                let exposure = self.parse_exposure(exposure)?;
                let read = if self.variant(read, "ExternalRead", "None").is_some() {
                    ExternalRead::None
                } else if self.variant(read, "ExternalRead", "Read").is_some() {
                    ExternalRead::Read
                } else if self.variant(read, "ExternalRead", "Take").is_some() {
                    ExternalRead::Take
                } else {
                    return None;
                };
                let write = self.boolean(write)?;
                if is_fixed_array {
                    FieldAccess::Region {
                        byte_length,
                        byte_alignment,
                        transfer_width_bits,
                        observation: access_vocabulary::ObservationModel::External,
                        permissions: access_vocabulary::AccessPermissions {
                            read: matches!(read, ExternalRead::Read),
                            take: matches!(read, ExternalRead::Take),
                            write,
                            swap: false,
                            atomic: Default::default(),
                        },
                        exposure,
                    }
                } else {
                    FieldAccess::External {
                        transfer_width_bits,
                        read,
                        write,
                        exposure,
                    }
                }
            } else {
                return None;
            };
            let key = access
                .entries()
                .iter()
                .find(|entry| entry.field() == member_name)?
                .key();
            access.set(key, field_access).ok()?;
        }
        Some(access)
    }
}
pub(super) fn placement(
    context: &SideTableContext<'_>,
    layout: &Identifier,
    access: &Identifier,
    schema: &str,
    fields: &[RecordField],
) -> Option<ValidatedPlacement> {
    let plan = Plan(context);
    let report = plan.layout(layout, schema, fields)?;
    let decisions = plan.access(access, schema, fields, &report)?;
    access_admission::validate_placement(report, decisions, BoundaryReach::from_services([])).ok()
}
