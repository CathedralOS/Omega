//! Lower a placed borrow into a checked access view. The policy grants
//! operations on accessor leaves, never plain membership on the source record.
mod policy;
use super::access::{library_member, unsupported};
use super::bodies::BodyLowerer;
use super::context::{LoweredRecordMetadata, MachineSource, SideTableContext};
use crate::body::{
    CallTarget, DomainInstance, Expression, ExpressionKind, RecordField, RecordType, Signature,
    StorageShape, ValueType,
};
use crate::read::access_views::{
    ReadAccessView, ReadAccessViewField, publication, register_accessor_boundary,
};
pub(super) use policy::{issuer_plan, policy_plan};
use semantic_vocabulary::{MachineId, SemanticDomainId, StructuralTypeId};
use syntax_trees::expression::{ExpressionNode, TableCallExpression};
use syntax_trees::item::Item;
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};
use terminal_check_tables::Checked;
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity, TerminalAccessor, TerminalAccessorKind,
};

const LAYOUT: &[&str] = &["language", "core", "memory", "layout"];
const ACCESS: &[&str] = &["language", "core", "memory", "access"];
const REFLECT: &[&str] = &["language", "core", "types", "reflect"];

pub(super) fn is_plan(context: &SideTableContext<'_>, source: MachineSource) -> bool {
    let MachineSource::ConformanceMember {
        conformance_item, ..
    } = source
    else {
        return false;
    };
    let Item::Conformance(item) = context.syntax.items.item(conformance_item) else {
        return false;
    };
    ["FixedLayout", "AccessPolicy"].iter().any(|name| {
        library_member(
            context,
            std::slice::from_ref(&item.trait_name),
            LAYOUT,
            name,
        )
    }) && context
        .machine_decl(source)
        .is_some_and(|machine| machine.name.as_str(context.syntax) == "plan")
}

fn record(
    context: &mut SideTableContext<'_>,
    identity: String,
    fields: Vec<RecordField>,
) -> StructuralTypeId {
    let field_names = fields.iter().map(|field| field.identity.clone()).collect();
    context.record_metadata.push(LoweredRecordMetadata {
        owner: None,
        field_names,
        case_names: Vec::new(),
        case_field_names: Vec::new(),
    });
    context.records.push(RecordType {
        identity,
        shape: StorageShape::Record(fields),
        multiplicity: StructuralMultiplicity::Affine,
        cleanup: None,
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    })
}

pub(super) fn placed(
    context: &mut SideTableContext<'_>,
    machine: MachineId,
    reference: TypeReferenceHandle,
) -> Checked<Option<StructuralTypeId>> {
    if !reference.is_valid() {
        return Ok(None);
    }
    let syntax = context.syntax;
    let types = &syntax.type_references;
    let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = types.type_reference(reference)
    else {
        return Ok(None);
    };
    let [constraint] = types.constraints(*constraints) else {
        return Ok(None);
    };
    let name = constraint.name.as_str(syntax);
    let Some(definition) = context.domain_definition_by_name(name) else {
        return Ok(None);
    };
    let Some(policy) = definition.access_policy.as_deref() else {
        return Ok(None);
    };
    if policy.application.is_some() || policy_plan(context, policy).is_some() {
        return Ok(None);
    }
    let fail = || unsupported(machine);
    let [access] = policy.path.as_ref() else {
        return Err(fail());
    };
    if !constraint.arguments.is_empty()
        || !definition.index_arguments.is_empty()
        || !definition.facts.is_empty()
        || definition.alias.is_some()
        || definition.cleanup_selection.is_some()
        || !definition.type_parameters.is_empty()
    {
        return Err(fail());
    }
    let source = definition.name.source_span().source_id;
    let symbol = super::access::domain_symbol(context, definition).ok_or_else(fail)?;
    let domain = DomainInstance {
        identity: SemanticDomainId(symbol),
        declaration: symbols::SymbolHandle::from_arena_index(symbol),
    };
    let mut expansion = *base_type;
    if let TypeReferenceNode::Named(alias) = types.type_reference(expansion) {
        let mut aliases = syntax.root_items().filter_map(|item| match item {
            Item::TypeAlias(item)
                if item.name.source_span().source_id == source
                    && item.name.as_str(syntax) == alias.as_str(syntax) =>
            {
                Some(item)
            }
            _ => None,
        });
        let item = aliases.next().ok_or_else(fail)?;
        if aliases.next().is_some() || !item.type_parameters.is_empty() {
            return Err(fail());
        }
        expansion = item.authored_expansion;
    }
    if !expansion.is_valid() {
        return Err(fail());
    }
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = types.type_reference(expansion)
    else {
        return Err(fail());
    };
    let [schema_ref, layout_ref] = types.type_reference_handles(*arguments) else {
        return Err(fail());
    };
    let TypeReferenceNode::Named(layout) = types.type_reference(*layout_ref) else {
        return Err(fail());
    };
    if !library_member(
        context,
        std::slice::from_ref(base_name),
        LAYOUT,
        "LayoutStorage",
    ) || context.format_schema_type_reference(*schema_ref)
        != context.format_schema_type_reference(definition.target_type)
    {
        return Err(fail());
    }
    let policy_identity = format!("side_table::{name}#{symbol}@{}", layout.as_str(syntax));
    if let Some(view) = context
        .views
        .iter()
        .find(|view| view.domain == domain && view.policy_identity == policy_identity)
    {
        return Ok(Some(view.carrier));
    }
    let ty = context
        .type_reference_type(definition.target_type)
        .ok_or_else(fail)?;
    let Some(ValueType::Record(schema, ..)) = context.lower_type(machine, ty, &[])? else {
        return Err(fail());
    };
    let row = context.records.get(schema).ok_or_else(fail)?;
    let schema_identity = row.identity.clone();
    let view_identity =
        terminal_psi::canonical_access_view_identity(&policy_identity, &schema_identity);
    let StorageShape::Record(schema_fields) = &row.shape else {
        return Err(fail());
    };
    let schema_fields = schema_fields.clone();
    let placement = policy::placement(
        context,
        layout,
        access,
        &context.format_schema_type_reference(*schema_ref),
        &schema_fields,
    )
    .ok_or_else(|| {
        crate::refuse(
            machine,
            terminal_check_tables::Construct::Machine,
            crate::Unserved::Type("unsettled fixed layout or access plan"),
        )
    })?;
    let mut fields = Vec::new();
    let mut members = Vec::new();
    let mut image_fields = Vec::new();
    for (slot, entry) in placement.access().plan().entries().iter().enumerate() {
        let field = schema_fields
            .iter()
            .find(|field| field.identity == entry.field())
            .ok_or_else(fail)?;
        image_fields.push(field.id);
        let accessor = record(
            context,
            format!("{view_identity}::accessor::{}", field.identity),
            Vec::new(),
        );
        let mut operations = Vec::new();
        for operation in entry.access().operation_names() {
            let kind = match operation {
                "read" => TerminalAccessorKind::Read,
                "write" => TerminalAccessorKind::Write,
                "take" => TerminalAccessorKind::Take,
                "swap" => TerminalAccessorKind::Swap,
                _ => return Err(fail()),
            };
            let boundary = register_accessor_boundary(
                &mut context.boundaries,
                &view_identity,
                &field.identity,
                accessor,
                field.value_type,
                kind,
            );
            operations.push(TerminalAccessor { kind, boundary });
        }
        let id = context.allocate_field_id();
        members.push(RecordField {
            id,
            identity: field.identity.clone(),
            value_type: ValueType::record(accessor),
            byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
        });
        let layout_slot = placement
            .layout()
            .entries
            .iter()
            .position(|layout_entry| layout_entry.field == entry.field())
            .ok_or_else(fail)?;
        let byte_offset = placement
            .layout()
            .offsets
            .as_ref()
            .and_then(|offsets| offsets.get(layout_slot))
            .copied()
            .ok_or_else(fail)?;
        fields.push(ReadAccessViewField {
            access_slot: slot as u32,
            schema_field_symbol: symbols::SymbolHandle::invalid(),
            schema_field_identity: field.identity.clone(),
            view_field_id: id,
            view_field_identity: field.identity.clone(),
            accessor,
            accessor_leaf: accessor,
            byte_offset,
            leaf_byte_size: policy::width(field).ok_or_else(fail)?.into(),
            operations,
        });
    }
    let carrier = record(context, view_identity.clone(), members);
    context.views.push(ReadAccessView {
        carrier,
        schema,
        layout_record: schema,
        domain,
        policy_identity,
        policy_plan_machine_identity: format!("{}::plan", access.as_str(syntax)),
        schema_identity,
        view_identity,
        placement,
        image_fields,
        fields,
    });
    Ok(Some(carrier))
}

pub(super) fn publish(
    context: &SideTableContext<'_>,
    entry: MachineId,
    signatures: &arena::IdTable<MachineId, Signature>,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    if context.views.is_empty() {
        return Ok(());
    }
    publication::publish_access_view_storage(&context.views, entry, module)?;
    publication::publish_access_view_plans(&context.views, module);
    publication::publish_access_view_inputs(
        signatures,
        |machine, position| {
            let items = &context.syntax.items;
            let plan = context
                .machine_plans
                .iter()
                .find(|plan| plan.machine_id == machine)?;
            let declaration = context.machine_decl(plan.source)?;
            let state = items.state(
                *items
                    .state_handles(declaration.states)
                    .get(plan.state_index)?,
            );
            let parameter =
                items.state_parameter(*items.state_parameters(state.parameters).get(position)?);
            Some((
                parameter.name.as_str(context.syntax).to_owned(),
                parameter.is_const,
                parameter.is_mutable,
            ))
        },
        entry,
        module,
    )
}

impl BodyLowerer<'_, '_> {
    pub(super) fn access_operation(
        &mut self,
        call: &TableCallExpression,
        expected: Option<ValueType>,
        source: crate::SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if self.context.views.is_empty() || !call.callee.is_valid() {
            return Ok(None);
        }
        let expressions = &self.context.syntax.expressions;
        let ExpressionNode::Name { members, .. } = expressions.expression(call.callee) else {
            return Ok(None);
        };
        let path = expressions.identifier_path_members(*members);
        let machine = self.machine_id;
        let fail = || unsupported(machine);
        let args = expressions.expression_handles(call.arguments);
        if library_member(self.context, path, ACCESS, "view_mut") {
            let [argument] = args else { return Err(fail()) };
            let ExpressionNode::Borrow(borrow) = expressions.expression(*argument) else {
                return Err(fail());
            };
            let Some(ValueType::Record(carrier, ..)) = expected else {
                return Err(fail());
            };
            let [source_argument, view_argument] = call.machine_arguments.as_ref() else {
                return Err(fail());
            };
            let [source_type] = source_argument.path.as_ref() else {
                return Err(fail());
            };
            if source_argument.application.is_some()
                || placed(self.context, machine, view_argument.type_reference)? != Some(carrier)
            {
                return Err(fail());
            }
            let view = self
                .context
                .views
                .iter()
                .find(|view| view.carrier == carrier)
                .ok_or_else(fail)?;
            let schema = view.schema;
            let item = self
                .context
                .item_for_symbol(view.domain.identity.0)
                .ok_or_else(fail)?;
            let Item::Domain(domain) = self.context.syntax.items.item(item) else {
                return Err(fail());
            };
            if self
                .context
                .format_schema_type_reference(domain.target_type)
                != source_type.as_str(self.context.syntax)
            {
                return Err(fail());
            }
            let place = self.lower_expression(borrow.target)?;
            if borrow.access != language_core::ReferenceAccess::Mutable
                || place.result != Some(ValueType::record(schema))
            {
                return Err(fail());
            }
            let reference = self.context.intern_reference_record(
                machine,
                ValueType::record(carrier),
                StructuralAccess::MutableBorrow,
            )?;
            return Ok(Some(Expression {
                source,
                call_context: None,
                result: Some(ValueType::record(reference)),
                kind: ExpressionKind::EstablishAccessReference {
                    access: borrow.access,
                    place: Box::new(place),
                    resident: None,
                },
            }));
        }
        if library_member(self.context, path, LAYOUT, "read") {
            let [argument] = args else {
                return Err(fail());
            };
            let ExpressionNode::Borrow(borrow) = expressions.expression(*argument) else {
                return Err(fail());
            };
            if borrow.access != language_core::ReferenceAccess::Shared {
                return Err(fail());
            }
            let place = self.lower_expression(borrow.target)?;
            let Some(ValueType::Record(leaf, ..)) = place.result else {
                return Err(fail());
            };
            let rejection_origin = match expressions.expression(borrow.target) {
                ExpressionNode::Member(member) => {
                    crate::SourceOrigin::of(member.member.source_span())
                }
                _ => place.source,
            };
            let field = self
                .context
                .views
                .iter()
                .flat_map(|view| &view.fields)
                .find(|field| field.accessor_leaf == leaf)
                .ok_or_else(fail)?;
            let boundary = field
                .operations
                .iter()
                .find(|operation| operation.kind == TerminalAccessorKind::Read)
                .ok_or_else(|| {
                    crate::reject(
                        machine,
                        rejection_origin,
                        format!(
                            "field `{}` is not readable under its access policy",
                            field.view_field_identity
                        ),
                    )
                })?
                .boundary;
            let [accessor, result_type] = call.machine_arguments.as_ref() else {
                return Err(fail());
            };
            let application = accessor.application.as_deref().ok_or_else(fail)?;
            let [element] = application.arguments.as_ref() else {
                return Err(fail());
            };
            let expected = self
                .context
                .boundaries
                .rows
                .get(boundary)
                .and_then(|row| row.signature.result)
                .ok_or_else(fail)?;
            let scalar = super::scalar_identity(expected).ok_or_else(fail)?;
            let same_scalar = [element, result_type].iter().all(|argument| {
                let [name] = argument.path.as_ref() else {
                    return false;
                };
                argument.application.is_none()
                    && application_identity::type_identity::compiler_type_identity(
                        name.as_str(self.context.syntax),
                    ) == scalar
            });
            if !library_member(self.context, &accessor.path, LAYOUT, "Accessor")
                || application.member.is_valid()
                || !application.lifetime_arguments.is_empty()
                || !same_scalar
            {
                return Err(fail());
            }
            let argument = Expression {
                source,
                call_context: None,
                result: place.result,
                kind: ExpressionKind::Borrow {
                    access: borrow.access,
                    place: Box::new(place),
                    home: None,
                    window: None,
                },
            };
            return Ok(Some(Expression {
                source,
                call_context: None,
                result: Some(expected),
                kind: ExpressionKind::Call {
                    callee: CallTarget::Boundary {
                        boundary,
                        installed_interrupt: None,
                    },
                    required_contract: None,
                    static_reach_binding: None,
                    static_reach_arguments: Vec::new(),
                    forwarded_binders: Vec::new(),
                    proof_arguments: Vec::new(),
                    arguments: vec![argument],
                    designated: None,
                },
            }));
        }
        if library_member(self.context, path, LAYOUT, "write") {
            let [argument, value] = args else {
                return Err(fail());
            };
            let ExpressionNode::Borrow(borrow) = expressions.expression(*argument) else {
                return Err(fail());
            };
            if borrow.access != language_core::ReferenceAccess::Mutable {
                return Err(fail());
            }
            let place = self.lower_expression(borrow.target)?;
            let Some(ValueType::Record(leaf, ..)) = place.result else {
                return Err(fail());
            };
            let boundary = self
                .context
                .views
                .iter()
                .flat_map(|view| &view.fields)
                .find(|field| field.accessor_leaf == leaf)
                .and_then(|field| {
                    field
                        .operations
                        .iter()
                        .find(|operation| operation.kind == TerminalAccessorKind::Write)
                })
                .ok_or_else(|| {
                    crate::refuse(
                        machine,
                        terminal_check_tables::Construct::Machine,
                        crate::Unserved::Call(
                            "access policy does not authorize a write to this field",
                        ),
                    )
                })?
                .boundary;
            let value = self.lower_expression(*value)?;
            let [accessor, argument_type] = call.machine_arguments.as_ref() else {
                return Err(fail());
            };
            let application = accessor.application.as_deref().ok_or_else(fail)?;
            let [element] = application.arguments.as_ref() else {
                return Err(fail());
            };
            let expected = self
                .context
                .boundaries
                .rows
                .get(boundary)
                .and_then(|row| row.signature.parameters.get(1))
                .copied()
                .ok_or_else(fail)?;
            let scalar = super::scalar_identity(expected).ok_or_else(fail)?;
            let same_scalar = [element, argument_type].iter().all(|argument| {
                let [name] = argument.path.as_ref() else {
                    return false;
                };
                argument.application.is_none()
                    && application_identity::type_identity::compiler_type_identity(
                        name.as_str(self.context.syntax),
                    ) == scalar
            });
            if !library_member(self.context, &accessor.path, LAYOUT, "Accessor")
                || application.member.is_valid()
                || !application.lifetime_arguments.is_empty()
                || value.result != Some(expected)
                || !same_scalar
            {
                return Err(fail());
            }
            let argument = Expression {
                source,
                call_context: None,
                result: place.result,
                kind: ExpressionKind::Borrow {
                    access: borrow.access,
                    place: Box::new(place),
                    home: None,
                    window: None,
                },
            };
            return Ok(Some(Expression {
                source,
                call_context: None,
                result: None,
                kind: ExpressionKind::Call {
                    callee: CallTarget::Boundary {
                        boundary,
                        installed_interrupt: None,
                    },
                    required_contract: None,
                    static_reach_binding: None,
                    static_reach_arguments: Vec::new(),
                    forwarded_binders: Vec::new(),
                    proof_arguments: Vec::new(),
                    arguments: vec![argument, value],
                    designated: None,
                },
            }));
        }
        Ok(None)
    }
}
