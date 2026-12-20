// Lowers placed borrows (`LayoutStorage<Schema, Layout> in Domain`) into checked
// access views whose policy grants operations on accessor leaves rather than
// plain membership on the source record.
//
// `placed` resolves a constrained `LayoutStorage` reference to a `ReadAccessView`
// by validating its `FixedLayout` and `AccessPolicy` plans through `policy::placement`,
// synthesizing an affine carrier record with one empty accessor-leaf record per
// permitted field, and registering a boundary callable for each authorized
// operation (`read`, `write`, `take`, `swap`). During body lowering,
// `access_operation`, `accessor_write_statement`, and `coerce_accessor_read`
// rewrite `view_mut`, `view_resident`/`view_resident_mut`, and leaf operations
// into `EstablishAccessReference` and those registered boundary calls; `publish`
// then emits the view storage, plans, and inputs onto the `TerminalModule`.

// This module handles only closed, target-independent plans recognized by
// `policy.rs` (no type parameters, no domain arguments, no policy applications).
// Issuance-only or reader/writer plans without `observe` stay on the ordinary
// access-domain path (`policy_plan` returns `Some`, so `placed` returns `Ok(None)`).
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
    ["Layout", "AccessPolicy"].iter().any(|name| {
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
        case_field_names: Default::default(),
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
    let lookup_name = name
        .strip_prefix('|')
        .and_then(|rest| rest.split_once("|::").map(|(_, tail)| tail))
        .unwrap_or(name);
    let Some(definition) = context
        .constraint_definition(reference, 0)
        .or_else(|| context.domain_definition_by_name(lookup_name))
    else {
        return Ok(None);
    };
    let Some(policy) = definition.access_policy.as_deref() else {
        return Ok(None);
    };
    if policy.application.is_some()
        || policy_plan(context, policy)
            .is_some_and(|plan| plan.observations.iter().all(|(_, demand)| demand.is_none()))
    {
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
        let Some(item) = aliases.next() else {
            return Ok(None);
        };
        if aliases.next().is_some() || !item.type_parameters.is_empty() {
            return Err(fail());
        }
        expansion = item.authored_expansion;
    }
    if !expansion.is_valid() {
        return Ok(None);
    }
    let TypeReferenceNode::Generic {
        base_name,
        arguments,
        ..
    } = types.type_reference(expansion)
    else {
        return Ok(None);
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
        if matches!(entry.access(), access_vocabulary::FieldAccess::Inaccessible) {
            continue;
        }
        let field = schema_fields
            .iter()
            .find(|field| field.identity == entry.field())
            .ok_or_else(fail)?;
        let array_element = match field.value_type {
            ValueType::Record(owner, ..) => match context.records.get(owner).map(|r| &r.shape) {
                Some(StorageShape::FixedArray {
                    element,
                    qualification,
                    length,
                }) => {
                    let elem_value_type = match context.records.get(*element).map(|r| &r.shape) {
                        Some(StorageShape::PrimitiveScalar {
                            scalar_type,
                            qualification: elem_qual,
                        }) => ValueType::Scalar(*scalar_type, *elem_qual),
                        _ => {
                            ValueType::Record(*element, *qualification, crate::body::Regions::NONE)
                        }
                    };
                    Some((elem_value_type, *length))
                }
                _ => None,
            },
            _ => None,
        };
        let (accessor, accessor_leaf, leaf_value_type) =
            if let Some((element, length)) = array_element {
                let leaf = record(
                    context,
                    format!("{view_identity}::accessor::{}::leaf", field.identity),
                    Vec::new(),
                );
                context.record_metadata.push(LoweredRecordMetadata {
                    owner: None,
                    field_names: Vec::new(),
                    case_names: Vec::new(),
                    case_field_names: Default::default(),
                });
                let arr = context.records.push(RecordType {
                    identity: format!("{view_identity}::accessor::{}", field.identity),
                    shape: StorageShape::FixedArray {
                        element: leaf,
                        qualification: crate::body::Qualification::NONE,
                        length,
                    },
                    multiplicity: StructuralMultiplicity::Affine,
                    cleanup: None,
                    requires: Vec::new(),
                    authored_layout: None,
                    has_erased_lifetimes: false,
                    erased: Vec::new(),
                });
                (arr, leaf, element)
            } else {
                let leaf = record(
                    context,
                    format!("{view_identity}::accessor::{}", field.identity),
                    Vec::new(),
                );
                (leaf, leaf, field.value_type)
            };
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
                accessor_leaf,
                leaf_value_type,
                kind,
            );
            operations.push(TerminalAccessor { kind, boundary });
        }
        image_fields.push(field.id);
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
            schema_field_identity: field.identity.clone(),
            view_field_id: id,
            view_field_identity: field.identity.clone(),
            accessor,
            accessor_leaf,
            byte_offset,
            leaf_byte_size: policy::leaf_layout(context, field).ok_or_else(fail)?.0,
            operations,
        });
    }
    let carrier = record(context, view_identity.clone(), members);
    context.views.push(ReadAccessView {
        carrier,
        schema,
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
    if context.views.is_empty() && context.access_lifecycles.is_empty() {
        return Ok(());
    }
    if !context.views.is_empty() {
        publication::publish_access_view_storage(&context.views, entry, module)?;
        publication::publish_access_view_plans(&context.views, module);
    }
    publish_access_lifecycles(context, entry, module)?;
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

pub(super) fn is_placed_borrow(
    context: &mut SideTableContext<'_>,
    machine: MachineId,
    call: &TableCallExpression,
) -> Checked<bool> {
    let [_, view] = call.machine_arguments.as_ref() else {
        return Ok(false);
    };
    if !call.callee.is_valid() {
        return Ok(false);
    }
    let expressions = &context.syntax.expressions;
    let ExpressionNode::Name { members, .. } = expressions.expression(call.callee) else {
        return Ok(false);
    };
    Ok(library_member(
        context,
        expressions.identifier_path_members(*members),
        ACCESS,
        "view_mut",
    ) && placed(context, machine, view.type_reference)?.is_some())
}

impl BodyLowerer<'_, '_> {
    fn check_mutable_view_target(
        &self,
        expr: &Expression,
        source: crate::SourceOrigin,
    ) -> Checked<()> {
        let mut cursor = expr;
        loop {
            match &cursor.kind {
                ExpressionKind::Field { base, .. }
                | ExpressionKind::Index { base, .. }
                | ExpressionKind::Payload { base, .. } => {
                    cursor = base;
                }
                ExpressionKind::Referent(inner) => {
                    if let Some(ValueType::Record(ref_rec, ..)) = inner.result
                        && matches!(
                            self.context.records.get(ref_rec).map(|r| &r.shape),
                            Some(StorageShape::Reference {
                                access: StructuralAccess::SharedBorrow,
                                ..
                            })
                        )
                    {
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            "this operation requires a mutable placed access view",
                        ));
                    }
                    cursor = inner;
                }
                ExpressionKind::Slot(slot_index) => {
                    if let Some(sig) = self.signatures.get(self.machine_id)
                        && sig.borrowed.iter().any(|borrowed| {
                            borrowed.position == *slot_index
                                && borrowed.access == language_core::ReferenceAccess::Shared
                        })
                    {
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            "this operation requires a mutable placed access view",
                        ));
                    }
                    if let Some(ValueType::Record(ref_rec, ..)) = cursor.result
                        && matches!(
                            self.context.records.get(ref_rec).map(|r| &r.shape),
                            Some(StorageShape::Reference {
                                access: StructuralAccess::SharedBorrow,
                                ..
                            })
                        )
                    {
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            "this operation requires a mutable placed access view",
                        ));
                    }
                    return Ok(());
                }
                _ => {
                    if let Some(ValueType::Record(ref_rec, ..)) = cursor.result
                        && matches!(
                            self.context.records.get(ref_rec).map(|r| &r.shape),
                            Some(StorageShape::Reference {
                                access: StructuralAccess::SharedBorrow,
                                ..
                            })
                        )
                    {
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            "this operation requires a mutable placed access view",
                        ));
                    }
                    return Ok(());
                }
            }
        }
    }

    pub(super) fn access_operation(
        &mut self,
        call: &TableCallExpression,
        expected: Option<ValueType>,
        source: crate::SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if !call.callee.is_valid() {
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
            if self.context.views.is_empty() {
                return Ok(None);
            }
            let [argument] = args else { return Err(fail()) };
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
                .item_for_symbol(view.domain.declaration.arena_index())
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
            let place = if let ExpressionNode::Borrow(borrow) = expressions.expression(*argument) {
                let place = self.lower_expression(borrow.target)?;
                if borrow.access != language_core::ReferenceAccess::Mutable
                    || place.result != Some(ValueType::record(schema))
                {
                    return Err(fail());
                }
                place
            } else {
                let borrowed = self.lower_expression(*argument)?;
                let Some(ValueType::Record(ref_rec, ..)) = borrowed.result else {
                    return Err(fail());
                };
                if ref_rec == schema {
                    borrowed
                } else {
                    let Some(StorageShape::Reference {
                        access: StructuralAccess::MutableBorrow,
                        referent,
                    }) = self.context.records.get(ref_rec).map(|r| &r.shape)
                    else {
                        return Err(fail());
                    };
                    if *referent != schema {
                        return Err(fail());
                    }
                    Expression {
                        source: borrowed.source,
                        call_context: None,
                        result: Some(ValueType::record(schema)),
                        kind: ExpressionKind::Referent(Box::new(borrowed)),
                    }
                }
            };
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
                    access: language_core::ReferenceAccess::Mutable,
                    place: Box::new(place),
                    resident: None,
                },
            }));
        }
        if library_member(self.context, path, ACCESS, "view_resident_mut")
            || library_member(self.context, path, ACCESS, "view_resident")
        {
            let is_mut = library_member(self.context, path, ACCESS, "view_resident_mut");
            let [argument] = args else { return Err(fail()) };
            let required_access = if is_mut {
                language_core::ReferenceAccess::Mutable
            } else {
                language_core::ReferenceAccess::Shared
            };
            let arg_source = crate::SourceOrigin::of(expressions.source_span(*argument));
            let place = if let ExpressionNode::Borrow(borrow) = expressions.expression(*argument) {
                if borrow.access != required_access {
                    return Err(fail());
                }
                self.lower_expression(borrow.target)?
            } else {
                let borrowed = self.lower_expression(*argument)?;
                let Some(ValueType::Record(rec_id, qual, regions)) = borrowed.result else {
                    return Err(fail());
                };
                if let Some(StorageShape::Reference { access, referent }) =
                    self.context.records.get(rec_id).map(|r| &r.shape)
                {
                    if is_mut && *access != StructuralAccess::MutableBorrow {
                        return Err(fail());
                    }
                    Expression {
                        source: borrowed.source,
                        call_context: None,
                        result: Some(ValueType::Record(*referent, qual, regions)),
                        kind: ExpressionKind::Referent(Box::new(borrowed)),
                    }
                } else {
                    borrowed
                }
            };
            let [placement_argument, source_argument, view_argument] =
                call.machine_arguments.as_ref()
            else {
                return Err(fail());
            };
            let expand_type_alias_ref =
                |context: &SideTableContext<'_>,
                 mut r: syntax_trees::types::TypeReferenceHandle| {
                    for _ in 0..16 {
                        if !r.is_valid() {
                            break;
                        }
                        if let TypeReferenceNode::Named(alias) =
                            context.syntax.type_references.type_reference(r)
                        {
                            let next = context
                                .resolved
                                .type_symbol(context.dense_index, r)
                                .and_then(|sym| context.item_for_symbol(sym.raw()))
                                .and_then(|h| match context.syntax.items.item(h) {
                                    Item::TypeAlias(a) if a.type_parameters.is_empty() => {
                                        if a.expansion.is_valid() {
                                            Some(a.expansion)
                                        } else if a.authored_expansion.is_valid() {
                                            Some(a.authored_expansion)
                                        } else {
                                            None
                                        }
                                    }
                                    _ => None,
                                })
                                .or_else(|| {
                                    let alias_source = alias.source_span().source_id;
                                    let alias_name = alias.as_str(context.syntax);
                                    context.syntax.root_items().find_map(|item| match item {
                                        Item::TypeAlias(a)
                                            if a.type_parameters.is_empty()
                                                && a.name.source_span().source_id
                                                    == alias_source
                                                && a.name.as_str(context.syntax) == alias_name =>
                                        {
                                            if a.expansion.is_valid() {
                                                Some(a.expansion)
                                            } else if a.authored_expansion.is_valid() {
                                                Some(a.authored_expansion)
                                            } else {
                                                None
                                            }
                                        }
                                        _ => None,
                                    })
                                });
                            if let Some(next) = next
                                && next != r
                            {
                                r = next;
                                continue;
                            }
                        }
                        break;
                    }
                    r
                };
            let mut placement_ref =
                expand_type_alias_ref(self.context, placement_argument.type_reference);
            if !placement_ref.is_valid()
                && let [alias] = placement_argument.path.as_ref()
            {
                let alias_source = alias.source_span().source_id;
                let alias_name = alias.as_str(self.context.syntax);
                if let Some(expanded) = self.context.syntax.root_items().find_map(|item| match item
                {
                    Item::TypeAlias(a)
                        if a.type_parameters.is_empty()
                            && a.name.source_span().source_id == alias_source
                            && a.name.as_str(self.context.syntax) == alias_name =>
                    {
                        if a.expansion.is_valid() {
                            Some(a.expansion)
                        } else if a.authored_expansion.is_valid() {
                            Some(a.authored_expansion)
                        } else {
                            None
                        }
                    }
                    _ => None,
                }) {
                    placement_ref = expanded;
                }
            }
            let placement_label = if placement_argument.type_reference.is_valid() {
                self.context
                    .format_schema_type_reference(placement_argument.type_reference)
            } else {
                placement_argument
                    .path
                    .iter()
                    .map(|p| p.as_str(self.context.syntax))
                    .collect::<Vec<_>>()
                    .join("::")
            };
            let source_label = if source_argument.type_reference.is_valid() {
                self.context
                    .format_schema_type_reference(source_argument.type_reference)
            } else {
                source_argument
                    .path
                    .iter()
                    .map(|p| p.as_str(self.context.syntax))
                    .collect::<Vec<_>>()
                    .join("::")
            };
            let (placement_base_ref, placement_domains): (
                syntax_trees::types::TypeReferenceHandle,
                Vec<(u32, String)>,
            ) = if placement_ref.is_valid()
                && let TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } = *self
                    .context
                    .syntax
                    .type_references
                    .type_reference(placement_ref)
                && !constraints.is_empty()
            {
                let mut doms = Vec::new();
                for (ordinal, constraint) in self
                    .context
                    .syntax
                    .type_references
                    .constraints(constraints)
                    .iter()
                    .enumerate()
                {
                    let name = constraint.name.as_str(self.context.syntax);
                    let lookup = name
                        .strip_prefix('|')
                        .and_then(|rest| rest.split_once("|::").map(|(_, tail)| tail))
                        .unwrap_or(name);
                    if let Some(def) = self
                        .context
                        .constraint_definition(placement_ref, ordinal)
                        .or_else(|| self.context.domain_definition_by_name(lookup))
                        && let Some(sym) = super::access::domain_symbol(self.context, def)
                    {
                        let qname = super::contracts::format_domain_qualified_name(
                            self.context.syntax,
                            def,
                        );
                        doms.push((sym, qname));
                    }
                }
                (base_type, doms)
            } else {
                return Err(crate::reject(
                    machine,
                    source,
                    format!(
                        "placement index `{placement_label}` must name a domain-qualified type"
                    ),
                ));
            };
            let placement_base_ty = self.context.type_reference_type(placement_base_ref);
            let source_arg_ty = if source_argument.type_reference.is_valid() {
                self.context
                    .type_reference_type(source_argument.type_reference)
            } else {
                self.context
                    .resolved
                    .static_argument_symbol(self.context.dense_index, source_argument)
                    .and_then(|sym| {
                        self.context
                            .typed
                            .symbol_type(sym.zero_based_index() as u32)
                    })
                    .or_else(|| match source_label.as_str() {
                        "u8" => Some(typed_trees::side_table::TypeId::U8),
                        "u16" => Some(typed_trees::side_table::TypeId::U16),
                        "u32" => Some(typed_trees::side_table::TypeId::U32),
                        "u64" => Some(typed_trees::side_table::TypeId::U64),
                        "i8" => Some(typed_trees::side_table::TypeId::I8),
                        "i16" => Some(typed_trees::side_table::TypeId::I16),
                        "i32" => Some(typed_trees::side_table::TypeId::I32),
                        "i64" => Some(typed_trees::side_table::TypeId::I64),
                        "bool" => Some(typed_trees::side_table::TypeId::BOOL),
                        "f32" => Some(typed_trees::side_table::TypeId::F32),
                        "f64" => Some(typed_trees::side_table::TypeId::F64),
                        "address" | "usize" => Some(typed_trees::side_table::TypeId::ADDRESS),
                        "isize" => Some(typed_trees::side_table::TypeId::ISIZE),
                        _ => {
                            let [single] = source_argument.path.as_ref() else {
                                return None;
                            };
                            let source_id = single.source_span().source_id;
                            let name = single.as_str(self.context.syntax);
                            self.context
                                .syntax
                                .roots
                                .items
                                .iter()
                                .find_map(|&item_handle| {
                                    let Item::Data(data) =
                                        self.context.syntax.items.item(item_handle)
                                    else {
                                        return None;
                                    };
                                    if data.name.source_span().source_id != source_id
                                        || data.name.as_str(self.context.syntax) != name
                                    {
                                        return None;
                                    }
                                    let sym = self
                                        .context
                                        .resolved
                                        .item_symbol(self.context.dense_index, item_handle)?;
                                    self.context
                                        .typed
                                        .symbol_type(sym.zero_based_index() as u32)
                                        .or_else(|| self.context.data_type_for_symbol(sym))
                                })
                        }
                    })
            };
            if let (Some(p_base), Some(s_ty)) = (placement_base_ty, source_arg_ty)
                && p_base != s_ty
            {
                return Err(crate::reject(
                    machine,
                    source,
                    format!(
                        "placement index `{placement_label}` does not qualify the supplied value type `{source_label}`"
                    ),
                ));
            }
            let Some(ValueType::Record(extent_carrier, qualification, _)) = place.result else {
                return Err(fail());
            };
            let extent_record = self.context.records.get(extent_carrier).ok_or_else(fail)?;
            let StorageShape::Record(extent_fields) = &extent_record.shape else {
                return Err(fail());
            };
            let (base_ordinal, length_ordinal) = self
                .context
                .resolved
                .extent_field_ordinals()
                .ok_or_else(fail)?;
            let base = extent_fields
                .get(base_ordinal as usize)
                .ok_or_else(fail)?
                .id;
            let length = extent_fields
                .get(length_ordinal as usize)
                .ok_or_else(fail)?
                .id;
            let mut granted = None;
            let mut resident = None;
            let mut resident_def = None;
            for member in qualification.domains.members() {
                let domain_sym = member.declaration.arena_index();
                match self.context.resolved.intrinsic(domain_sym) {
                    Some(
                        symbol_resolved_trees::side_table::IntrinsicDeclaration::ExtentGranted,
                    ) => {
                        granted = Some(member);
                    }
                    Some(
                        symbol_resolved_trees::side_table::IntrinsicDeclaration::ExtentResident,
                    ) => {
                        resident = Some(member);
                        if let Some(domain_item) = self.context.item_for_symbol(domain_sym)
                            && let Item::Domain(domain_decl) =
                                self.context.syntax.items.item(domain_item)
                        {
                            resident_def = Some(domain_decl);
                        }
                    }
                    _ => {}
                }
            }
            let Some(granted) = granted else {
                return Err(crate::reject(
                    machine,
                    arg_source,
                    "resident view requires `Extent::Granted` custody",
                ));
            };
            let Some(resident) = resident else {
                return Err(crate::reject(
                    machine,
                    arg_source,
                    "resident view requires `Extent::Resident` custody",
                ));
            };
            if let Some(resident_decl) = resident_def
                && placement_ref.is_valid()
                && (source_argument.type_reference.is_valid() || source_arg_ty.is_some())
            {
                let expected_resident = super::access::instance_with_argument_refs(
                    self.context,
                    resident_decl,
                    machine,
                    &[
                        (placement_ref, placement_base_ty),
                        (source_argument.type_reference, source_arg_ty),
                    ],
                    self.spec_type_args,
                )?;
                if resident != expected_resident {
                    let actual_set = crate::body::DomainSet::EMPTY
                        .with(granted)
                        .and_then(|s| s.with(resident))
                        .unwrap_or(qualification.domains);
                    let expected_set = crate::body::DomainSet::EMPTY
                        .with(granted)
                        .and_then(|s| s.with(expected_resident))
                        .unwrap_or(crate::body::DomainSet::EMPTY);
                    let body_owner = self.names.machine.clone();
                    return Err(crate::reject(
                        machine,
                        arg_source,
                        format!(
                            "this value's type carries {} and the parameter it is passed for declares {} while reading the body of `{body_owner}`",
                            self.context.format_domain_set(actual_set, "Extent"),
                            self.context.format_domain_set(expected_set, "Extent"),
                        ),
                    ));
                }
            }
            let view_ref = expand_type_alias_ref(self.context, view_argument.type_reference);
            let view_domains: Vec<(u32, String)> = if view_ref.is_valid()
                && let TypeReferenceNode::Constrained { constraints, .. } =
                    *self.context.syntax.type_references.type_reference(view_ref)
            {
                let mut doms = Vec::new();
                for (ordinal, constraint) in self
                    .context
                    .syntax
                    .type_references
                    .constraints(constraints)
                    .iter()
                    .enumerate()
                {
                    let name = constraint.name.as_str(self.context.syntax);
                    let lookup = name
                        .strip_prefix('|')
                        .and_then(|rest| rest.split_once("|::").map(|(_, tail)| tail))
                        .unwrap_or(name);
                    if let Some(def) = self
                        .context
                        .constraint_definition(view_ref, ordinal)
                        .or_else(|| self.context.domain_definition_by_name(lookup))
                        && let Some(sym) = super::access::domain_symbol(self.context, def)
                    {
                        let qname = super::contracts::format_domain_qualified_name(
                            self.context.syntax,
                            def,
                        );
                        doms.push((sym, qname));
                    }
                }
                doms
            } else {
                Vec::new()
            };
            let mut placement_syms: Vec<u32> = placement_domains.iter().map(|(s, _)| *s).collect();
            placement_syms.sort_unstable();
            placement_syms.dedup();
            let mut view_syms: Vec<u32> = view_domains.iter().map(|(s, _)| *s).collect();
            view_syms.sort_unstable();
            view_syms.dedup();
            if placement_syms != view_syms {
                let p_names = placement_domains
                    .iter()
                    .map(|(_, n)| n.as_str())
                    .collect::<Vec<_>>()
                    .join(" & ");
                let v_names = view_domains
                    .iter()
                    .map(|(_, n)| n.as_str())
                    .collect::<Vec<_>>()
                    .join(" & ");
                return Err(crate::reject(
                    machine,
                    source,
                    format!(
                        "resident placement carries `{p_names}` but the requested view carries `{v_names}`"
                    ),
                ));
            }
            let Some(ValueType::Record(carrier, ..)) = expected else {
                return Err(crate::reject(
                    machine,
                    source,
                    "resident view needs evaluated layout, content, profile and policy custody",
                ));
            };
            let [source_type] = source_argument.path.as_ref() else {
                return Err(fail());
            };
            if source_argument.application.is_some()
                || placed(self.context, machine, view_argument.type_reference)? != Some(carrier)
            {
                return Err(crate::reject(
                    machine,
                    source,
                    "resident view needs evaluated layout, content, profile and policy custody",
                ));
            }
            let Some(view) = self
                .context
                .views
                .iter()
                .find(|view| view.carrier == carrier)
            else {
                return Err(crate::reject(
                    machine,
                    source,
                    "resident view needs evaluated layout, content, profile and policy custody",
                ));
            };
            let view_domain_symbol = view.domain.declaration.arena_index();
            let item = self
                .context
                .item_for_symbol(view_domain_symbol)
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
            let reference = self.context.intern_reference_record(
                machine,
                ValueType::record(carrier),
                if is_mut {
                    StructuralAccess::MutableBorrow
                } else {
                    StructuralAccess::SharedBorrow
                },
            )?;
            return Ok(Some(Expression {
                source,
                call_context: None,
                result: Some(ValueType::record(reference)),
                kind: ExpressionKind::EstablishAccessReference {
                    access: required_access,
                    place: Box::new(place),
                    resident: Some(crate::body::ReadResidentReference {
                        extent_carrier,
                        base,
                        length,
                        granted,
                        resident,
                    }),
                },
            }));
        }
        if self.context.views.is_empty() {
            return Ok(None);
        }
        let accessor_kind = if library_member(self.context, path, LAYOUT, "read") {
            Some(TerminalAccessorKind::Read)
        } else if library_member(self.context, path, LAYOUT, "write") {
            Some(TerminalAccessorKind::Write)
        } else if library_member(self.context, path, LAYOUT, "take") {
            Some(TerminalAccessorKind::Take)
        } else if library_member(self.context, path, LAYOUT, "swap") {
            Some(TerminalAccessorKind::Swap)
        } else {
            None
        };
        if let Some(accessor_kind) = accessor_kind {
            let (borrow_arg, value_arg) = match accessor_kind {
                TerminalAccessorKind::Read | TerminalAccessorKind::Take => {
                    let [argument] = args else {
                        return Err(fail());
                    };
                    (*argument, None)
                }
                TerminalAccessorKind::Write | TerminalAccessorKind::Swap => {
                    let [argument, value] = args else {
                        return Err(fail());
                    };
                    (*argument, Some(*value))
                }
            };
            let ExpressionNode::Borrow(borrow) = expressions.expression(borrow_arg) else {
                return Err(fail());
            };
            let required_access = match accessor_kind {
                TerminalAccessorKind::Read => language_core::ReferenceAccess::Shared,
                TerminalAccessorKind::Write
                | TerminalAccessorKind::Take
                | TerminalAccessorKind::Swap => language_core::ReferenceAccess::Mutable,
            };
            if borrow.access != required_access {
                return Err(fail());
            }
            let place = self.lower_expression(borrow.target)?;
            let Some(ValueType::Record(leaf, ..)) = place.result else {
                return Err(fail());
            };
            if required_access == language_core::ReferenceAccess::Mutable {
                self.check_mutable_view_target(&place, source)?;
            }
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
            let denied_reason = match accessor_kind {
                TerminalAccessorKind::Read => "is not readable",
                TerminalAccessorKind::Write => "is not writable",
                TerminalAccessorKind::Take => "does not permit take",
                TerminalAccessorKind::Swap => "does not permit swap",
            };
            let boundary = field
                .operations
                .iter()
                .find(|operation| operation.kind == accessor_kind)
                .ok_or_else(|| {
                    crate::reject(
                        machine,
                        rejection_origin,
                        format!(
                            "field `{}` {denied_reason} under its access policy{}",
                            field.view_field_identity,
                            if accessor_kind == TerminalAccessorKind::Write {
                                " (the access policy does not authorize a write)"
                            } else {
                                ""
                            }
                        ),
                    )
                })?
                .boundary;
            let lowered_value = match value_arg {
                Some(value) => Some(self.lower_expression(value)?),
                None => None,
            };
            let [accessor, argument_type] = call.machine_arguments.as_ref() else {
                return Err(fail());
            };
            let application = accessor.application.as_deref().ok_or_else(fail)?;
            let [element] = application.arguments.as_ref() else {
                return Err(fail());
            };
            let row = self
                .context
                .boundaries
                .rows
                .get(boundary)
                .ok_or_else(fail)?;
            let leaf_type = match accessor_kind {
                TerminalAccessorKind::Read | TerminalAccessorKind::Take => row.signature.result,
                TerminalAccessorKind::Write | TerminalAccessorKind::Swap => {
                    row.signature.parameters.get(1).copied()
                }
            }
            .ok_or_else(fail)?;
            let result_type = row.signature.result;
            let same_type = [element, argument_type].iter().all(|argument| {
                let [name] = argument.path.as_ref() else {
                    return false;
                };
                if argument.application.is_some() {
                    return false;
                }
                match leaf_type {
                    ValueType::Record(record, ..) => self
                        .context
                        .record_metadata_for(record)
                        .and_then(|metadata| metadata.owner)
                        .is_some_and(|owner| {
                            self.context
                                .resolved
                                .static_argument_symbol(self.context.dense_index, argument)
                                == Some(owner)
                        }),
                    _ => super::scalar_identity(leaf_type).is_some_and(|scalar| {
                        application_identity::type_identity::compiler_type_identity(
                            name.as_str(self.context.syntax),
                        ) == scalar
                    }),
                }
            });
            if !library_member(self.context, &accessor.path, LAYOUT, "Accessor")
                || application.member.is_valid()
                || !application.lifetime_arguments.is_empty()
                || lowered_value
                    .as_ref()
                    .is_some_and(|value| value.result != Some(leaf_type))
                || !same_type
            {
                return Err(crate::reject(
                    machine,
                    source,
                    "placed accessor requires Accessor<Value> and its exact value type",
                ));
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
            let mut arguments = vec![argument];
            if let Some(value) = lowered_value {
                arguments.push(value);
            }
            return Ok(Some(Expression {
                source,
                call_context: None,
                result: result_type,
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
                    arguments,
                    designated: None,
                },
            }));
        }
        Ok(None)
    }

    pub(super) fn accessor_write_statement(
        &mut self,
        target: Expression,
        value: Expression,
        source: crate::SourceOrigin,
    ) -> Checked<Option<crate::body::Statement>> {
        let Some(ValueType::Record(leaf, ..)) = target.result else {
            return Ok(None);
        };
        let Some(field) = self
            .context
            .views
            .iter()
            .flat_map(|view| &view.fields)
            .find(|field| field.accessor_leaf == leaf)
        else {
            return Ok(None);
        };
        self.check_mutable_view_target(&target, source)?;
        if field.operations.is_empty() {
            return Err(crate::reject(
                self.machine_id,
                source,
                "this field is inaccessible under its access policy",
            ));
        }
        let boundary = field
            .operations
            .iter()
            .find(|operation| operation.kind == TerminalAccessorKind::Write)
            .ok_or_else(|| {
                crate::reject(
                    self.machine_id,
                    source,
                    "this field is not writable under its access policy",
                )
            })?
            .boundary;
        let borrow_arg = Expression {
            source,
            call_context: None,
            result: target.result,
            kind: ExpressionKind::Borrow {
                access: language_core::ReferenceAccess::Mutable,
                place: Box::new(target),
                home: None,
                window: None,
            },
        };
        Ok(Some(crate::body::Statement::Evaluate {
            expression: Expression {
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
                    arguments: vec![borrow_arg, value],
                    designated: None,
                },
            },
            discards_result: true,
        }))
    }

    pub(super) fn coerce_accessor_read_any(&mut self, expr: &mut Expression) -> Checked<bool> {
        self.coerce_accessor_read_inner(expr, None)
    }

    pub(super) fn coerce_accessor_read(
        &mut self,
        expr: &mut Expression,
        expected: ValueType,
    ) -> Checked<bool> {
        self.coerce_accessor_read_inner(expr, Some(expected))
    }

    fn coerce_accessor_read_inner(
        &mut self,
        expr: &mut Expression,
        expected: Option<ValueType>,
    ) -> Checked<bool> {
        let Some(ValueType::Record(leaf, ..)) = expr.result else {
            return Ok(false);
        };
        if matches!(expected, Some(ValueType::Record(expected_rec, ..)) if expected_rec == leaf) {
            return Ok(false);
        }
        let Some(field) = self
            .context
            .views
            .iter()
            .flat_map(|view| &view.fields)
            .find(|field| field.accessor_leaf == leaf)
        else {
            let is_view_or_region = self.context.views.iter().any(|view| {
                view.carrier == leaf
                    || view.fields.iter().any(|field| {
                        field.accessor == leaf && field.accessor != field.accessor_leaf
                    })
            });
            if is_view_or_region {
                return Err(crate::reject(
                    self.machine_id,
                    expr.source,
                    "cannot copy a placed access view or accessor region by value",
                ));
            }
            return Ok(false);
        };
        let source = expr.source;
        if field.operations.is_empty() {
            return Err(crate::reject(
                self.machine_id,
                source,
                "this field is inaccessible under its access policy",
            ));
        }
        let boundary = field
            .operations
            .iter()
            .find(|operation| operation.kind == TerminalAccessorKind::Read)
            .ok_or_else(|| {
                crate::reject(
                    self.machine_id,
                    source,
                    "this field is not readable under its access policy",
                )
            })?
            .boundary;
        let result_type = self
            .context
            .boundaries
            .rows
            .get(boundary)
            .and_then(|row| row.signature.result);
        let place = std::mem::replace(
            expr,
            Expression {
                source,
                call_context: None,
                result: None,
                kind: ExpressionKind::Zero,
            },
        );
        let borrow_arg = Expression {
            source,
            call_context: None,
            result: place.result,
            kind: ExpressionKind::Borrow {
                access: language_core::ReferenceAccess::Shared,
                place: Box::new(place),
                home: None,
                window: None,
            },
        };
        *expr = Expression {
            source,
            call_context: None,
            result: result_type,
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
                arguments: vec![borrow_arg],
                designated: None,
            },
        };
        Ok(true)
    }
}

fn boundary_reachable_from_entry(
    module: &terminal_psi::TerminalModule,
    entry: MachineId,
    target: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    let mut visited = Vec::new();
    let mut pending = vec![entry];
    while let Some(machine_id) = pending.pop() {
        if visited.contains(&machine_id) {
            continue;
        }
        visited.push(machine_id);
        let Some(machine) = module.machine(machine_id) else {
            continue;
        };
        if machine
            .boundary_invocations()
            .any(|call| call.boundary == target)
        {
            return true;
        }
        for call in machine.module_invocations() {
            pending.push(call.inputs.callee);
        }
    }
    false
}

fn publish_access_lifecycles(
    context: &SideTableContext<'_>,
    entry: MachineId,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    use terminal_psi::{
        BoundaryMachineResult, StructuralPathQualification, StructuralPathSegment,
        StructuralTypeShape, TerminalAccessLifecycleExecution, TerminalAccessLifecycleOperation,
        TerminalAccessLifecyclePlan, TerminalAccessOwner, TerminalAccessProfileRequirement,
        TerminalAccessStorage,
    };

    if context.access_lifecycles.is_empty() {
        return Ok(());
    }
    let malformed = |detail: &'static str| crate::publication::identity(entry, detail);
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    let result = (|| -> Checked<()> {
        let mut plans = Vec::with_capacity(context.access_lifecycles.len());
        for lifecycle in &context.access_lifecycles {
            let boundary_decl = module
                .boundary_machine(lifecycle.boundary)
                .ok_or_else(|| malformed("access lifecycle boundary was not published"))?;
            let is_profile_supply_requirement = |req: super::BoundaryRequirement| -> bool {
                let Some(trait_item) = context.item_for_symbol(req.owner.raw()) else {
                    return false;
                };
                let Item::Trait(trait_decl) = context.syntax.items.item(trait_item) else {
                    return false;
                };
                if trait_decl.name.as_str(context.syntax) != "ResourceProfileSupply" {
                    return false;
                }
                if context.sources.and_then(|sources| {
                    sources.bundled_core_file(trait_decl.name.source_span().source_id)
                }) != Some(language_core::bundled_files::BundledFile::CoreLayout)
                {
                    return false;
                }
                let method_sig = context.syntax.items.state_signature(req.signature);
                method_sig.name.as_str(context.syntax) == "profile"
            };
            let mut profile_requirements = Vec::with_capacity(lifecycle.role_types.len());
            for &role_type in &lifecycle.role_types {
                let mut specialized_ids: Vec<semantic_vocabulary::BoundaryMachineId> = context
                    .specialized_boundary_methods
                    .iter()
                    .filter(|method| {
                        method.type_args.as_slice() == [role_type]
                            && is_profile_supply_requirement(method.requirement)
                    })
                    .map(|method| method.boundary_id)
                    .collect();
                specialized_ids.sort_unstable();
                specialized_ids.dedup();
                let supply_id = match specialized_ids.as_slice() {
                    [id] => *id,
                    [_, _, ..] => {
                        return Err(malformed(
                            "access lifecycle matched multiple ResourceProfileSupply::<Role>::profile boundaries",
                        ));
                    }
                    [] => {
                        let mut fallback_ids: Vec<semantic_vocabulary::BoundaryMachineId> = context
                            .lowered_requirements
                            .iter()
                            .filter(|entry| {
                                is_profile_supply_requirement(entry.requirement)
                                    && !context.specialized_boundary_methods.iter().any(|method| {
                                        method.boundary_id == entry.boundary
                                            && method.type_args.as_slice() != [role_type]
                                    })
                            })
                            .map(|entry| entry.boundary)
                            .collect();
                        fallback_ids.sort_unstable();
                        fallback_ids.dedup();
                        match fallback_ids.as_slice() {
                            [id] => *id,
                            [] => {
                                return Err(malformed(
                                    "access lifecycle has no published ResourceProfileSupply::<Role>::profile boundary",
                                ));
                            }
                            [_, _, ..] => {
                                return Err(malformed(
                                    "access lifecycle matched multiple ResourceProfileSupply::<Role>::profile boundaries",
                                ));
                            }
                        }
                    }
                };
                let supply_decl = module
                    .boundary_machine(supply_id)
                    .ok_or_else(|| malformed("profile supply boundary was not published"))?;
                profile_requirements.push(TerminalAccessProfileRequirement {
                    boundary: supply_id,
                    owner: supply_decl.owner.clone(),
                    callable: supply_decl.identity,
                });
            }
            let (extent_carrier, schema) = match &lifecycle.target {
                crate::read::access_views::ReadAccessLifecycleTarget::Resident {
                    extent_carrier,
                    schema,
                } => (*extent_carrier, *schema),
                crate::read::access_views::ReadAccessLifecycleTarget::Run {
                    schema,
                    schema_identity,
                    policy_identity,
                    policy_plan_machine_identity,
                } => {
                    publish_run_access_lifecycle(
                        context,
                        module,
                        &mut identities,
                        &mut plans,
                        lifecycle,
                        boundary_decl,
                        &profile_requirements,
                        *schema,
                        schema_identity,
                        policy_identity,
                        policy_plan_machine_identity,
                        malformed,
                    )?;
                    continue;
                }
            };
            let matched_view = context
                .views
                .iter()
                .find(|view| view.schema == schema || view.carrier == schema);
            let storage_param = boundary_decl
                .structural_parameters
                .first()
                .ok_or_else(|| malformed("access lifecycle lost its extent parameter"))?;
            let (granted, vacant, resident) = if lifecycle.operation
                == TerminalAccessLifecycleOperation::View
            {
                let [granted] = storage_param.qualifications.as_slice() else {
                    return Err(malformed(
                        "view lifecycle extent lost its unique Granted domain",
                    ));
                };
                (*granted, None, None)
            } else {
                let BoundaryMachineResult::Structural(result_decl) = &boundary_decl.result else {
                    return Err(malformed(
                        "resident lifecycle must return an owned structural outcome",
                    ));
                };
                let result_type = module
                    .structural_type(result_decl.structural_type)
                    .ok_or_else(|| malformed("resident lifecycle outcome type is absent"))?;
                let StructuralTypeShape::Sum { cases } = &result_type.shape else {
                    return Err(malformed("resident lifecycle outcome is not a sum"));
                };
                let ready_case = cases
                    .first()
                    .ok_or_else(|| malformed("resident lifecycle outcome has no case"))?;
                let ready_field = ready_case.fields.first().ok_or_else(|| {
                    malformed("resident lifecycle outcome case has no extent field")
                })?;
                let (ready_domains, _) = StructuralPathQualification::select(
                    &result_decl.qualifications,
                    &result_decl.projected_qualifications,
                    &[
                        StructuralPathSegment::Case(ready_case.id),
                        StructuralPathSegment::Field(ready_field.identity),
                    ],
                );
                let shared: Vec<_> = storage_param
                    .qualifications
                    .iter()
                    .copied()
                    .filter(|domain| ready_domains.contains(domain))
                    .collect();
                let [granted] = shared.as_slice() else {
                    return Err(malformed(
                        "resident lifecycle extent lost its unique shared Granted domain",
                    ));
                };
                let input_other: Vec<_> = storage_param
                    .qualifications
                    .iter()
                    .copied()
                    .filter(|domain| *domain != *granted)
                    .collect();
                let output_other: Vec<_> = ready_domains
                    .iter()
                    .copied()
                    .filter(|domain| *domain != *granted)
                    .collect();
                let ([input_other], [output_other]) =
                    (input_other.as_slice(), output_other.as_slice())
                else {
                    return Err(malformed(
                        "resident lifecycle extent must transition between Vacant and Resident",
                    ));
                };
                let (vacant, resident) =
                    if lifecycle.operation == TerminalAccessLifecycleOperation::Initialize {
                        (Some(*input_other), Some(*output_other))
                    } else {
                        (Some(*output_other), Some(*input_other))
                    };
                (*granted, vacant, resident)
            };
            let extent_record = context
                .records
                .get(extent_carrier)
                .ok_or_else(|| malformed("access lifecycle extent carrier is absent"))?;
            let extent_meta = context
                .record_metadata
                .get(extent_carrier)
                .ok_or_else(|| malformed("access lifecycle extent metadata is absent"))?;
            let StorageShape::Record(extent_fields) = &extent_record.shape else {
                return Err(malformed("access lifecycle extent is not a record"));
            };
            let field_id_named = |target_name: &str| {
                extent_meta
                    .field_names
                    .iter()
                    .position(|name| name == target_name)
                    .and_then(|idx| extent_fields.get(idx))
                    .map(|field| field.id)
            };
            let base = field_id_named("base")
                .ok_or_else(|| malformed("access lifecycle extent has no base field"))?;
            let length = field_id_named("length")
                .ok_or_else(|| malformed("access lifecycle extent has no length field"))?;
            if let Some(view) = matched_view {
                let policy_identity = identities.intern(&view.policy_identity);
                let policy_plan_machine_identity =
                    identities.intern(&view.policy_plan_machine_identity);
                let schema_identity = identities.intern(&view.schema_identity);
                plans.push(TerminalAccessLifecyclePlan {
                    boundary: lifecycle.boundary,
                    target: None,
                    operation: lifecycle.operation,
                    execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                        profile_type: Some(lifecycle.profile_carrier),
                        profile_requirements,
                    },
                    storage: TerminalAccessStorage {
                        carrier: extent_carrier,
                        owner: TerminalAccessOwner::Extent,
                        base,
                        length,
                        granted,
                        vacant,
                        resident,
                    },
                    schema: view.schema,
                    image_fields: view.image_fields.clone(),
                    policy_identity,
                    policy_plan_machine_identity,
                    schema_identity,
                    placement: view.placement.clone(),
                });
            } else if lifecycle.operation == TerminalAccessLifecycleOperation::View
                && let Some(layout_row) = context
                    .layout_storage_records
                    .iter()
                    .find(|row| row.record_id == schema)
            {
                let mut matching_entries: Vec<_> = context
                    .prepared
                    .fixed_layouts
                    .iter()
                    .filter(|entry| {
                        entry.value_symbol_id == layout_row.value_symbol_id
                            && entry.policy_symbol_id == layout_row.policy_symbol_id
                            && entry.policy_const_args == layout_row.policy_const_args
                    })
                    .collect();
                matching_entries.sort_by(|left, right| left.target_name.cmp(&right.target_name));
                matching_entries.dedup_by(|left, right| left.target_name == right.target_name);
                if matching_entries.is_empty() {
                    if !boundary_reachable_from_entry(module, entry, lifecycle.boundary) {
                        continue;
                    }
                    return Err(malformed(
                        "access lifecycle has no fixed layout realization",
                    ));
                }
                let schema_meta = context.record_metadata.get(schema);
                let schema_identity_text = context
                    .records
                    .get(schema)
                    .map(|rec| rec.identity.as_str())
                    .unwrap_or("");
                let schema_identity = identities.intern(schema_identity_text);
                let image_fields: Vec<_> = layout_row
                    .field_pairs
                    .iter()
                    .map(|&(record_field, _)| record_field)
                    .collect();
                for layout_entry in matching_entries {
                    let mut entries = Vec::with_capacity(layout_entry.field_storages.len());
                    let mut offsets = Vec::with_capacity(layout_entry.field_storages.len());
                    for fp in &layout_entry.field_storages {
                        let offset = match &fp.storage {
                            semantic_vocabulary::AuthoredFieldStorage::Scalar {
                                byte_offset,
                                ..
                            }
                            | semantic_vocabulary::AuthoredFieldStorage::Repeated {
                                byte_offset,
                                ..
                            }
                            | semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset } => {
                                *byte_offset
                            }
                            semantic_vocabulary::AuthoredFieldStorage::Fragmented(_) => {
                                return Err(malformed(
                                    "fragmented field storage is unsupported in View lifecycle",
                                ));
                            }
                        };
                        let field_name = schema_meta
                            .and_then(|meta| meta.field_names.get(fp.declaration_position as usize))
                            .cloned()
                            .unwrap_or_else(|| format!("field_{}", fp.declaration_position));
                        offsets.push(offset);
                        entries.push(layout_plans::LayoutFieldEntryReport {
                            field: field_name,
                            member_identity: None,
                            placement: layout_plans::LayoutPlacementReport::At { offset },
                        });
                    }
                    let report = layout_plans::LayoutPlanReport {
                        schema_report_fingerprint: 0,
                        entries,
                        offsets: Some(offsets),
                        size: Some(layout_entry.byte_size),
                        align: layout_entry.byte_alignment,
                    };
                    let decisions = access_admission::AccessFields::inaccessible(&report)
                        .map_err(|_| malformed("fixed layout view access plan is invalid"))?;
                    let placement = access_admission::validate_placement(
                        report,
                        decisions,
                        access_vocabulary::BoundaryReach::from_services([]),
                    )
                    .map_err(|_| malformed("fixed layout view placement failed admission"))?;
                    let policy_identity = identities.intern(&layout_entry.policy_identity);
                    let policy_plan_machine_identity =
                        identities.intern(&layout_entry.plan_identity);
                    plans.push(TerminalAccessLifecyclePlan {
                        boundary: lifecycle.boundary,
                        target: Some(terminal_psi::TargetLayoutInput {
                            target: layout_entry.target_name.clone(),
                            pointer_size: layout_entry.pointer_size,
                            pointer_alignment: layout_entry.pointer_alignment,
                            case_tag_size: layout_entry.case_tag_size,
                            case_tag_alignment: layout_entry.case_tag_alignment,
                            little_endian: layout_entry.little_endian,
                        }),
                        operation: lifecycle.operation,
                        execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                            profile_type: Some(lifecycle.profile_carrier),
                            profile_requirements: profile_requirements.clone(),
                        },
                        storage: TerminalAccessStorage {
                            carrier: extent_carrier,
                            owner: TerminalAccessOwner::Extent,
                            base,
                            length,
                            granted,
                            vacant,
                            resident,
                        },
                        schema,
                        image_fields: image_fields.clone(),
                        policy_identity,
                        policy_plan_machine_identity,
                        schema_identity,
                        placement,
                    });
                }
            } else {
                return Err(malformed("access lifecycle has no placed access view"));
            }
        }
        plans.sort_by(|left, right| {
            (
                left.boundary,
                left.target.as_ref().map(|target| target.target.as_str()),
            )
                .cmp(&(
                    right.boundary,
                    right.target.as_ref().map(|target| target.target.as_str()),
                ))
        });
        module.access.access_lifecycle_plans = plans;
        Ok(())
    })();
    module.identities = identities.build();
    result
}

#[allow(clippy::too_many_arguments)]
fn publish_run_access_lifecycle(
    context: &SideTableContext<'_>,
    module: &terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    plans: &mut Vec<terminal_psi::TerminalAccessLifecyclePlan>,
    lifecycle: &crate::read::access_views::ReadAccessLifecycle,
    boundary_decl: &terminal_psi::BoundaryMachineDeclaration,
    profile_requirements: &[terminal_psi::TerminalAccessProfileRequirement],
    schema: StructuralTypeId,
    schema_identity: &str,
    policy_identity: &str,
    policy_plan_machine_identity: &str,
    malformed: impl Fn(&'static str) -> terminal_check_tables::Refusal,
) -> Checked<()> {
    use terminal_psi::{
        BoundaryMachineResult, StructuralPathQualification, StructuralPathSegment,
        StructuralTypeShape, TerminalAccessLifecycleExecution, TerminalAccessLifecycleOperation,
        TerminalAccessLifecyclePlan, TerminalAccessOwner, TerminalAccessStorage,
    };

    let (run_carrier, extent_carrier, granted, vacant, live, singleton) = match lifecycle.operation
    {
        TerminalAccessLifecycleOperation::Initialize => {
            let storage_param = boundary_decl
                .structural_parameters
                .first()
                .ok_or_else(|| malformed("run initialization lost its extent parameter"))?;
            let extent_carrier = storage_param.structural_type;
            let BoundaryMachineResult::Structural(result_decl) = &boundary_decl.result else {
                return Err(malformed(
                    "run initialization must return an owned structural outcome",
                ));
            };
            let result_type = module
                .structural_type(result_decl.structural_type)
                .ok_or_else(|| malformed("run initialization outcome type is absent"))?;
            let StructuralTypeShape::Sum { cases } = &result_type.shape else {
                return Err(malformed("run initialization outcome is not a sum"));
            };
            let ready_case = cases
                .first()
                .ok_or_else(|| malformed("run initialization outcome has no Ready case"))?;
            let view_field = ready_case
                .fields
                .first()
                .ok_or_else(|| malformed("run initialization Ready case has no view field"))?;
            let run_carrier = view_field
                .field_type
                .as_structural()
                .ok_or_else(|| malformed("run initialization view is not a Run record"))?;
            let (run_storage_field_ident, _) =
                run_record_field_identities(module, run_carrier, extent_carrier)
                    .ok_or_else(|| malformed("run initialization lost its Run fields"))?;
            let (view_domains, _) = StructuralPathQualification::select(
                &result_decl.qualifications,
                &result_decl.projected_qualifications,
                &[
                    StructuralPathSegment::Case(ready_case.id),
                    StructuralPathSegment::Field(view_field.identity),
                ],
            );
            let (storage_domains, _) = StructuralPathQualification::select(
                &result_decl.qualifications,
                &result_decl.projected_qualifications,
                &[
                    StructuralPathSegment::Case(ready_case.id),
                    StructuralPathSegment::Field(view_field.identity),
                    StructuralPathSegment::Field(run_storage_field_ident),
                ],
            );
            let [granted] = storage_domains.as_slice() else {
                return Err(malformed(
                    "run initialization lost its unique Granted domain",
                ));
            };
            let input_vacant: Vec<_> = storage_param
                .qualifications
                .iter()
                .copied()
                .filter(|domain| *domain != *granted)
                .collect();
            let [vacant] = input_vacant.as_slice() else {
                return Err(malformed(
                    "run initialization lost its unique Vacant domain",
                ));
            };
            let (live, singleton) = classify_run_init_domains(module, run_carrier, &view_domains)
                .ok_or_else(|| {
                malformed("run initialization Ready view must carry Live and Singleton domains")
            })?;
            (
                run_carrier,
                extent_carrier,
                *granted,
                *vacant,
                live,
                Some(singleton),
            )
        }
        TerminalAccessLifecycleOperation::MoveOut => {
            let run_param = boundary_decl
                .structural_parameters
                .first()
                .ok_or_else(|| malformed("run extraction lost its Run parameter"))?;
            let run_carrier = run_param.structural_type;
            let [live] = run_param.qualifications.as_slice() else {
                return Err(malformed("run extraction must carry exactly Run::Live"));
            };
            let BoundaryMachineResult::Structural(result_decl) = &boundary_decl.result else {
                return Err(malformed(
                    "run extraction must return an owned structural outcome",
                ));
            };
            let result_type = module
                .structural_type(result_decl.structural_type)
                .ok_or_else(|| malformed("run extraction outcome type is absent"))?;
            let StructuralTypeShape::Sum { cases } = &result_type.shape else {
                return Err(malformed("run extraction outcome is not a sum"));
            };
            let moved_case = cases
                .first()
                .ok_or_else(|| malformed("run extraction outcome has no Moved case"))?;
            let storage_field = moved_case
                .fields
                .first()
                .ok_or_else(|| malformed("run extraction Moved case has no storage field"))?;
            let extent_carrier = storage_field
                .field_type
                .as_structural()
                .ok_or_else(|| malformed("run extraction storage is not an Extent record"))?;
            let (run_storage_field_ident, _) =
                run_record_field_identities(module, run_carrier, extent_carrier)
                    .ok_or_else(|| malformed("run extraction lost its Run fields"))?;
            let (in_storage_domains, _) = StructuralPathQualification::select(
                &run_param.qualifications,
                &run_param.projected_qualifications,
                &[StructuralPathSegment::Field(run_storage_field_ident)],
            );
            let [granted] = in_storage_domains.as_slice() else {
                return Err(malformed("run extraction lost its unique Granted domain"));
            };
            let (out_storage_domains, _) = StructuralPathQualification::select(
                &result_decl.qualifications,
                &result_decl.projected_qualifications,
                &[
                    StructuralPathSegment::Case(moved_case.id),
                    StructuralPathSegment::Field(storage_field.identity),
                ],
            );
            let out_vacant: Vec<_> = out_storage_domains
                .iter()
                .copied()
                .filter(|domain| *domain != *granted)
                .collect();
            let [vacant] = out_vacant.as_slice() else {
                return Err(malformed("run extraction lost its unique Vacant domain"));
            };
            (run_carrier, extent_carrier, *granted, *vacant, *live, None)
        }
        TerminalAccessLifecycleOperation::Relocate => {
            let [run_param, dest_param, _, _] = boundary_decl.structural_parameters.as_slice()
            else {
                return Err(malformed(
                    "run relocation lost its four structural parameters",
                ));
            };
            let run_carrier = run_param.structural_type;
            let extent_carrier = dest_param.structural_type;
            let [live] = run_param.qualifications.as_slice() else {
                return Err(malformed(
                    "run relocation source must carry exactly Run::Live",
                ));
            };
            let (run_storage_field_ident, _) =
                run_record_field_identities(module, run_carrier, extent_carrier)
                    .ok_or_else(|| malformed("run relocation lost its Run fields"))?;
            let (in_storage_domains, _) = StructuralPathQualification::select(
                &run_param.qualifications,
                &run_param.projected_qualifications,
                &[StructuralPathSegment::Field(run_storage_field_ident)],
            );
            let [granted] = in_storage_domains.as_slice() else {
                return Err(malformed("run relocation lost its unique Granted domain"));
            };
            let dest_vacant: Vec<_> = dest_param
                .qualifications
                .iter()
                .copied()
                .filter(|domain| *domain != *granted)
                .collect();
            let [vacant] = dest_vacant.as_slice() else {
                return Err(malformed(
                    "run relocation destination lost its unique Vacant domain",
                ));
            };
            (run_carrier, extent_carrier, *granted, *vacant, *live, None)
        }
        TerminalAccessLifecycleOperation::View => {
            return Err(malformed(
                "borrowed view is not supported in typed run lifecycles",
            ));
        }
    };
    let (run_storage_field, run_count_field) =
        run_record_field_ids(module, run_carrier, extent_carrier)
            .ok_or_else(|| malformed("run lifecycle lost its Run fields"))?;
    let extent_record = context
        .records
        .get(extent_carrier)
        .ok_or_else(|| malformed("run lifecycle extent carrier is absent"))?;
    let extent_meta = context
        .record_metadata
        .get(extent_carrier)
        .ok_or_else(|| malformed("run lifecycle extent metadata is absent"))?;
    let StorageShape::Record(extent_fields) = &extent_record.shape else {
        return Err(malformed("run lifecycle extent is not a record"));
    };
    let field_id_named = |target_name: &str| {
        extent_meta
            .field_names
            .iter()
            .position(|name| name == target_name)
            .and_then(|idx| extent_fields.get(idx))
            .map(|field| field.id)
    };
    let base = field_id_named("base")
        .ok_or_else(|| malformed("run lifecycle extent has no base field"))?;
    let length = field_id_named("length")
        .ok_or_else(|| malformed("run lifecycle extent has no length field"))?;
    let policy_identity = identities.intern(policy_identity);
    let policy_plan_machine_identity = identities.intern(policy_plan_machine_identity);
    let schema_identity = identities.intern(schema_identity);
    let storage = TerminalAccessStorage {
        carrier: extent_carrier,
        owner: TerminalAccessOwner::Run {
            carrier: run_carrier,
            storage: run_storage_field,
            count: run_count_field,
            singleton,
        },
        base,
        length,
        granted,
        vacant: Some(vacant),
        resident: Some(live),
    };
    let realizations =
        build_native_run_placements(module, identities, schema).map_err(malformed)?;
    for (target_input, image_fields, placement) in realizations {
        plans.push(TerminalAccessLifecyclePlan {
            boundary: lifecycle.boundary,
            target: target_input,
            operation: lifecycle.operation,
            execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                profile_type: Some(lifecycle.profile_carrier),
                profile_requirements: profile_requirements.to_vec(),
            },
            storage: storage.clone(),
            schema,
            image_fields,
            policy_identity,
            policy_plan_machine_identity,
            schema_identity,
            placement,
        });
    }
    Ok(())
}

fn run_record_field_ids(
    module: &terminal_psi::TerminalModule,
    run_carrier: StructuralTypeId,
    extent_carrier: StructuralTypeId,
) -> Option<(
    semantic_vocabulary::StructuralFieldId,
    semantic_vocabulary::StructuralFieldId,
)> {
    let terminal_psi::StructuralTypeShape::Record { fields, .. } =
        &module.structural_type(run_carrier)?.shape
    else {
        return None;
    };
    let storage = fields.iter().find(|field| {
        !field.relevance.is_erased() && field.field_type.as_structural() == Some(extent_carrier)
    })?;
    let count = fields.iter().find(|field| {
        !field.relevance.is_erased()
            && field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer())
                .is_some_and(|integer| {
                    !integer.is_address()
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(64)
                })
    })?;
    Some((storage.id, count.id))
}

fn run_record_field_identities(
    module: &terminal_psi::TerminalModule,
    run_carrier: StructuralTypeId,
    extent_carrier: StructuralTypeId,
) -> Option<(
    terminal_psi::TerminalIdentityIndex,
    terminal_psi::TerminalIdentityIndex,
)> {
    let terminal_psi::StructuralTypeShape::Record { fields, .. } =
        &module.structural_type(run_carrier)?.shape
    else {
        return None;
    };
    let storage = fields.iter().find(|field| {
        !field.relevance.is_erased() && field.field_type.as_structural() == Some(extent_carrier)
    })?;
    let count = fields.iter().find(|field| {
        !field.relevance.is_erased()
            && field
                .field_type
                .scalar_type()
                .and_then(|scalar| scalar.as_integer())
                .is_some_and(|integer| {
                    !integer.is_address()
                        && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(64)
                })
    })?;
    Some((storage.identity, count.identity))
}

fn classify_run_init_domains(
    module: &terminal_psi::TerminalModule,
    run_carrier: StructuralTypeId,
    domains: &[semantic_vocabulary::StructuralDomainId],
) -> Option<(
    semantic_vocabulary::StructuralDomainId,
    semantic_vocabulary::StructuralDomainId,
)> {
    let [first, second] = domains else {
        return None;
    };
    let is_singleton = |id: semantic_vocabulary::StructuralDomainId| {
        module
            .types
            .structural_domains
            .iter()
            .find(|domain| domain.id == id && domain.carrier == run_carrier)
            .is_some_and(|domain| {
                domain.establishment_routes.is_none() && domain.predicate.is_some()
            })
    };
    match (is_singleton(*first), is_singleton(*second)) {
        (false, true) => Some((*first, *second)),
        (true, false) => Some((*second, *first)),
        _ => None,
    }
}

enum NativeAccessError {
    NeedsTarget,
    Other(&'static str),
}

fn build_native_run_placements(
    module: &terminal_psi::TerminalModule,
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    schema: StructuralTypeId,
) -> Result<
    Vec<(
        Option<terminal_psi::TargetLayoutInput>,
        Vec<semantic_vocabulary::StructuralFieldId>,
        access_admission::ValidatedPlacement,
    )>,
    &'static str,
> {
    match build_native_run_placement_for_target(module, identities, schema, None) {
        Ok((image_fields, placement)) => Ok(vec![(None, image_fields, placement)]),
        Err(NativeAccessError::NeedsTarget) => {
            const HOSTED_TARGETS: [&str; 7] = [
                "linux_arm64",
                "linux_x86_64",
                "macos_arm64",
                "macos_x86_64",
                "uefi_x86_64",
                "windows_arm64",
                "windows_x86_64",
            ];
            let mut results = Vec::with_capacity(HOSTED_TARGETS.len());
            for target_name in HOSTED_TARGETS {
                let input = terminal_psi::TargetLayoutInput {
                    target: target_name.to_owned(),
                    pointer_size: 8,
                    pointer_alignment: 8,
                    case_tag_size: 4,
                    case_tag_alignment: 4,
                    little_endian: true,
                };
                let (image_fields, placement) =
                    build_native_run_placement_for_target(module, identities, schema, Some(&input))
                        .map_err(|_| "run placement could not derive target layout")?;
                results.push((Some(input), image_fields, placement));
            }
            Ok(results)
        }
        Err(NativeAccessError::Other(detail)) => Err(detail),
    }
}

fn build_native_run_placement_for_target(
    module: &terminal_psi::TerminalModule,
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    schema: StructuralTypeId,
    target_input: Option<&terminal_psi::TargetLayoutInput>,
) -> Result<
    (
        Vec<semantic_vocabulary::StructuralFieldId>,
        access_admission::ValidatedPlacement,
    ),
    NativeAccessError,
> {
    use layout_plans::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};

    let carriers = target_input
        .map(|target| {
            let descriptor_byte_size =
                target
                    .pointer_size
                    .checked_mul(2)
                    .ok_or(NativeAccessError::Other(
                        "run placement target carrier geometry overflowed",
                    ))?;
            Ok(semantic_vocabulary::TargetCarrierLayout {
                pointer_byte_size: target.pointer_size,
                pointer_byte_alignment: target.pointer_alignment,
                descriptor_byte_size,
                descriptor_byte_alignment: target.pointer_alignment,
                case_tag_byte_size: target.case_tag_size,
                case_tag_byte_alignment: target.case_tag_alignment,
            })
        })
        .transpose()?;
    let mut geometry = terminal_semantics::ReferenceStorageGeometry::new(
        module.types.structural_types.iter(),
        |application| {
            Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                application,
            ))
        },
    )
    .with_target_carriers(carriers);
    let map_geometry_error = |error: terminal_semantics::StorageGeometryError| match error {
        terminal_semantics::StorageGeometryError::MissingCarrierLayout => {
            NativeAccessError::NeedsTarget
        }
        _ => NativeAccessError::Other("run placement could not compute record layout"),
    };
    let (total_size, total_align) = geometry.layout(schema).map_err(map_geometry_error)?;
    let record_fields = geometry.record_fields(schema).map_err(map_geometry_error)?;

    let mut entries = Vec::new();
    let mut offsets = Vec::new();
    let mut image_fields = Vec::new();
    let mut field_accesses = Vec::new();
    for (index, field) in record_fields.iter().enumerate() {
        if field.byte_size == 0 {
            continue;
        }
        let offset = field.byte_offset.ok_or(NativeAccessError::Other(
            "run placement field has no fixed byte offset",
        ))?;
        let name = identities
            .text(field.declaration.identity)
            .map(str::to_owned)
            .unwrap_or_else(|| format!("field_{index}"));
        entries.push(LayoutFieldEntryReport {
            field: name,
            member_identity: None,
            placement: LayoutPlacementReport::At { offset },
        });
        offsets.push(offset);
        image_fields.push(field.declaration.id);
        let access = if field.declaration.field_type.scalar_type().is_some() {
            let transfer_width_bits =
                u16::try_from(field.byte_size.saturating_mul(8)).map_err(|_| {
                    NativeAccessError::Other("run placement scalar field width overflowed")
                })?;
            access_vocabulary::FieldAccess::Stable {
                transfer_width_bits,
                operations: access_vocabulary::StablePermissions {
                    read: true,
                    take: false,
                    write: true,
                    swap: false,
                },
                exposure: access_vocabulary::AccessExposure::Exported,
            }
        } else {
            let transfer_bytes = field.byte_alignment.clamp(1, 8);
            let transfer_width_bits = u16::try_from(transfer_bytes * 8).map_err(|_| {
                NativeAccessError::Other("run placement region transfer width overflowed")
            })?;
            access_vocabulary::FieldAccess::Region {
                byte_length: field.byte_size,
                byte_alignment: field.byte_alignment,
                transfer_width_bits,
                observation: access_vocabulary::ObservationModel::Stable,
                permissions: access_vocabulary::AccessPermissions {
                    read: true,
                    take: false,
                    write: true,
                    swap: false,
                    atomic: Default::default(),
                },
                exposure: access_vocabulary::AccessExposure::Exported,
            }
        };
        field_accesses.push(access);
    }

    let layout_report = LayoutPlanReport {
        schema_report_fingerprint: 0,
        entries,
        offsets: Some(offsets),
        size: Some(total_size),
        align: total_align,
    };
    let mut access_fields = access_admission::AccessFields::inaccessible(&layout_report)
        .map_err(|_| NativeAccessError::Other("run placement failed to build access fields"))?;
    for (slot_index, access) in field_accesses.into_iter().enumerate() {
        let key = access_fields
            .key_at(slot_index)
            .ok_or(NativeAccessError::Other(
                "run placement lost its access field slot key",
            ))?;
        access_fields
            .set(key, access)
            .map_err(|_| NativeAccessError::Other("run placement rejected field access"))?;
    }
    let placement = access_admission::validate_placement(
        layout_report,
        access_fields,
        access_vocabulary::BoundaryReach::default(),
    )
    .map_err(|_| NativeAccessError::Other("run placement failed validation"))?;
    Ok((image_fields, placement))
}
