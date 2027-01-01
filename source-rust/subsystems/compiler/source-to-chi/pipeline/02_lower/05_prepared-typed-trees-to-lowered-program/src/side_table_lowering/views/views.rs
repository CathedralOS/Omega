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
// rewrite `view`/`view_mut` and leaf operations into `EstablishAccessReference`
// and those registered boundary calls; `publish` then emits the view storage,
// plans, and inputs onto the `TerminalModule`.

// This module handles only closed, target-independent plans settled by
// Stage 04 (no type parameters, no domain arguments, no policy applications).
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
    let field_names = fields
        .iter()
        .map(|field| std::sync::Arc::clone(&field.identity))
        .collect();
    context.record_metadata.push(LoweredRecordMetadata {
        field_names,
        ..Default::default()
    });
    context.records.push(RecordType::structural(
        std::sync::Arc::from(identity),
        StructuralMultiplicity::Affine,
        StorageShape::Record(std::sync::Arc::from(fields)),
    ))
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
        || !definition.type_parameters.is_empty()
    {
        return Err(fail());
    }
    let symbol = super::access::domain_symbol(context, definition).ok_or_else(fail)?;
    let domain = DomainInstance {
        identity: SemanticDomainId(symbol),
        declaration: symbols::SymbolHandle::from_arena_index(symbol),
    };
    let mut expansion = *base_type;
    if let TypeReferenceNode::Named(_) = types.type_reference(expansion) {
        let Some(Item::TypeAlias(item)) = context
            .resolved
            .type_symbol(context.dense_index, expansion)
            .and_then(|alias| context.item_for_symbol(alias.raw()))
            .map(|handle| syntax.items.item(handle))
        else {
            return Ok(None);
        };
        if !item.type_parameters.is_empty() {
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
    // Only LayoutStorage uses a schema and a placement plan. Other
    // resolved carriers keep their ordinary domain operation rules.
    if !library_member(
        context,
        std::slice::from_ref(base_name),
        LAYOUT,
        "LayoutStorage",
    ) {
        return Ok(None);
    }
    let [schema_ref, layout_ref] = types.type_reference_handles(*arguments) else {
        return Err(fail());
    };
    let TypeReferenceNode::Named(layout) = types.type_reference(*layout_ref) else {
        return Err(fail());
    };
    if context
        .resolved
        .type_symbol(context.dense_index, *schema_ref)
        .is_none_or(|schema| {
            Some(schema)
                != context
                    .resolved
                    .type_symbol(context.dense_index, definition.target_type)
        })
    {
        return Err(fail());
    }
    let policy_identity = format!("side_table::{name}#{symbol}@{}", layout.as_str(syntax));
    if let Some(view) = context.views.iter().find(|view| {
        view.domain == domain && view.policy_identity.as_ref() == policy_identity.as_str()
    }) {
        return Ok(Some(view.carrier));
    }
    let value_type = context
        .type_reference_type(definition.target_type)
        .ok_or_else(fail)?;
    let Some(ValueType::Record(schema, ..)) = context.lower_type(machine, value_type, &[])? else {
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
    let placement = policy::placement(context, *layout_ref, symbol, *schema_ref, &schema_fields)
        .ok_or_else(|| {
            crate::Unserved::Type("unsettled fixed layout or access plan").at_machine(machine)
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
            .find(|field| field.identity.as_ref() == entry.field())
            .ok_or_else(fail)?;
        let array_element = match field.value_type {
            ValueType::Record(owner, ..) => {
                match context.records.get(owner).map(|record| &record.shape) {
                    Some(StorageShape::FixedArray {
                        element,
                        qualification,
                        length,
                    }) => {
                        let elem_value_type =
                            match context.records.get(*element).map(|record| &record.shape) {
                                Some(StorageShape::PrimitiveScalar {
                                    scalar_type,
                                    qualification: elem_qual,
                                }) => ValueType::Scalar(*scalar_type, *elem_qual),
                                _ => ValueType::Record(
                                    *element,
                                    *qualification,
                                    crate::body::Regions::NONE,
                                ),
                            };
                        Some((elem_value_type, *length))
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        let (accessor, accessor_leaf, leaf_value_type) =
            if let Some((element, length)) = array_element {
                let leaf = record(
                    context,
                    format!("{view_identity}::accessor::{}::leaf", field.identity),
                    Vec::new(),
                );
                context
                    .record_metadata
                    .push(LoweredRecordMetadata::default());
                let accessor_array = context.records.push(RecordType::structural(
                    std::sync::Arc::from(format!("{view_identity}::accessor::{}", field.identity)),
                    StructuralMultiplicity::Affine,
                    StorageShape::FixedArray {
                        element: leaf,
                        qualification: crate::body::Qualification::NONE,
                        length,
                    },
                ));
                (accessor_array, leaf, element)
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
            .position(|layout_entry| layout_entry.field.as_ref() == entry.field())
            .ok_or_else(fail)?;
        let byte_offset = placement
            .layout()
            .offsets
            .as_ref()
            .and_then(|offsets| offsets.get(layout_slot))
            .copied()
            .ok_or_else(fail)?;
        let field_identity = std::sync::Arc::clone(&field.identity);
        fields.push(ReadAccessViewField {
            access_slot: slot as u32,
            schema_field_identity: std::sync::Arc::clone(&field_identity),
            view_field_id: id,
            view_field_identity: field_identity,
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
        policy_identity: std::sync::Arc::from(policy_identity),
        policy_plan_machine_identity: std::sync::Arc::from(format!(
            "{}::plan",
            access.as_str(syntax)
        )),
        schema_identity,
        view_identity: std::sync::Arc::from(view_identity),
        placement,
        image_fields,
        fields,
    });
    Ok(Some(carrier))
}

pub(super) struct PreExtractedLifecycleFixedLayout {
    pub(super) target: terminal_psi::TargetLayoutInput,
    pub(super) policy_identity: Box<str>,
    pub(super) plan_identity: Box<str>,
    pub(super) byte_size: u64,
    pub(super) byte_alignment: u64,
    pub(super) field_storages: Vec<(u32, semantic_vocabulary::AuthoredFieldStorage)>,
}

pub(super) struct PreExtractedViews {
    pub(super) machine_parameters: arena::IdTable<MachineId, Vec<(Box<str>, bool, bool)>>,
    pub(super) lifecycle_profile_supplies:
        Vec<Result<Vec<semantic_vocabulary::BoundaryMachineId>, &'static str>>,
    pub(super) lifecycle_fixed_layouts: Vec<Vec<PreExtractedLifecycleFixedLayout>>,
}

pub(super) fn pre_extract(context: &SideTableContext<'_>) -> PreExtractedViews {
    if context.views.is_empty() && context.access_lifecycles.is_empty() {
        return PreExtractedViews {
            machine_parameters: arena::IdTable::default(),
            lifecycle_profile_supplies: Vec::new(),
            lifecycle_fixed_layouts: Vec::new(),
        };
    }
    let items = &context.syntax.items;
    let mut machine_parameters: arena::IdTable<MachineId, Vec<(Box<str>, bool, bool)>> =
        arena::IdTable::default();
    for plan in &context.machine_plans {
        let params = context
            .machine_decl(plan.source)
            .and_then(|declaration| {
                let state = items.state(
                    *items
                        .state_handles(declaration.states)
                        .get(plan.state_index)?,
                );
                Some(
                    items
                        .state_parameters(state.parameters)
                        .iter()
                        .map(|&param_handle| {
                            let parameter = items.state_parameter(param_handle);
                            (
                                Box::from(parameter.name.as_str(context.syntax)),
                                parameter.is_const,
                                parameter.is_mutable,
                            )
                        })
                        .collect::<Vec<_>>(),
                )
            })
            .unwrap_or_default();
        machine_parameters.push(params);
    }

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
        if context
            .sources
            .and_then(|sources| sources.bundled_core_file(trait_decl.name.source_span().source_id))
            != Some(language_core::bundled_files::BundledFile::CoreLayout)
        {
            return false;
        }
        let method_signature = context.syntax.items.state_signature(req.signature);
        method_signature.name.as_str(context.syntax) == "profile"
    };

    let mut lifecycle_profile_supplies = Vec::with_capacity(context.access_lifecycles.len());
    let mut lifecycle_fixed_layouts = Vec::with_capacity(context.access_lifecycles.len());
    for lifecycle in &context.access_lifecycles {
        let crate::read::access_views::ReadAccessLifecycleTarget::Resident {
            extent_carrier,
            schema,
        } = lifecycle.target;
        let supplies = if let Some((_, [mode])) =
            context.data_instances.find_by_record(extent_carrier)
        {
            let mut resolved_ids = Vec::with_capacity(lifecycle.role_types.len());
            let mut supply_err: Option<&'static str> = None;
            for &role_type in &lifecycle.role_types {
                let mut ids = context
                    .specialized_boundary_methods
                    .iter()
                    .filter_map(|method| {
                        let [role, argument] = method.type_args.as_ref() else {
                            return None;
                        };
                        if *role != role_type || !is_profile_supply_requirement(method.requirement)
                        {
                            return None;
                        }
                        let (actual, _) = context.canonicalize_generic_arg(*argument, &[], 0);
                        (actual == *mode).then_some(method.boundary_id)
                    })
                    .collect::<Vec<_>>();
                ids.sort_unstable();
                ids.dedup();
                match ids.as_slice() {
                    [id] => resolved_ids.push(*id),
                    [] => {
                        supply_err =
                            Some("access lifecycle has no profile boundary for its role and mode");
                        break;
                    }
                    [_, _, ..] => {
                        supply_err = Some(
                            "access lifecycle matched multiple profile boundaries for its role and mode",
                        );
                        break;
                    }
                }
            }
            match supply_err {
                Some(message) => Err(message),
                None => Ok(resolved_ids),
            }
        } else {
            Err("access lifecycle lost its backing mode")
        };
        lifecycle_profile_supplies.push(supplies);

        let fixed = if lifecycle.operation == terminal_psi::TerminalAccessLifecycleOperation::View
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
                        && entry.policy_const_args.as_slice()
                            == layout_row.policy_const_args.as_ref()
                })
                .collect();
            matching_entries.sort_by(|left, right| left.target_name.cmp(&right.target_name));
            matching_entries.dedup_by(|left, right| left.target_name == right.target_name);
            matching_entries
                .into_iter()
                .map(|layout_entry| PreExtractedLifecycleFixedLayout {
                    target: terminal_psi::TargetLayoutInput {
                        target: layout_entry.target_name.as_ref().into(),
                        pointer_size: layout_entry.pointer_size,
                        pointer_alignment: layout_entry.pointer_alignment,
                        case_tag_size: layout_entry.case_tag_size,
                        case_tag_alignment: layout_entry.case_tag_alignment,
                        little_endian: layout_entry.little_endian,
                    },
                    policy_identity: layout_entry.policy_identity.clone(),
                    plan_identity: layout_entry.plan_identity.clone(),
                    byte_size: layout_entry.byte_size,
                    byte_alignment: layout_entry.byte_alignment,
                    field_storages: layout_entry
                        .field_storages
                        .iter()
                        .map(|fp| (fp.declaration_position, fp.storage.clone()))
                        .collect(),
                })
                .collect()
        } else {
            Vec::new()
        };
        lifecycle_fixed_layouts.push(fixed);
    }

    PreExtractedViews {
        machine_parameters,
        lifecycle_profile_supplies,
        lifecycle_fixed_layouts,
    }
}

pub(super) fn publish(
    detached: &super::context::DetachedSideTableContext,
    pre: &PreExtractedViews,
    entry: MachineId,
    signatures: &arena::IdTable<MachineId, Signature>,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    if detached.views.is_empty() && detached.access_lifecycles.is_empty() {
        return Ok(());
    }
    if !detached.views.is_empty() {
        publication::publish_access_view_storage(&detached.views, entry, module)?;
        publication::publish_access_view_plans(&detached.views, module);
    }
    publish_access_lifecycles(detached, pre, entry, module)?;
    publication::publish_access_view_inputs(
        signatures,
        |machine, position| {
            let (name, is_const, is_mutable) =
                pre.machine_parameters.get(machine)?.get(position)?;
            Some((name.to_string(), *is_const, *is_mutable))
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
    Ok(placed_access(context, call).is_some()
        && placed(context, machine, view.type_reference)?.is_some())
}

// Specialization and expression lowering must agree on which borrows
// establish a local view. Only backing operations need a resource profile.
fn placed_access(
    context: &SideTableContext<'_>,
    call: &TableCallExpression,
) -> Option<(language_core::ReferenceAccess, StructuralAccess)> {
    if !call.callee.is_valid() {
        return None;
    }
    let expressions = &context.syntax.expressions;
    let ExpressionNode::Name { members, .. } = expressions.expression(call.callee) else {
        return None;
    };
    let path = expressions.identifier_path_members(*members);
    match path.last()?.as_str(context.syntax).rsplit("::").next()? {
        "view" if library_member(context, path, ACCESS, "view") => Some((
            language_core::ReferenceAccess::Shared,
            StructuralAccess::SharedBorrow,
        )),
        "view_mut" if library_member(context, path, ACCESS, "view_mut") => Some((
            language_core::ReferenceAccess::Mutable,
            StructuralAccess::MutableBorrow,
        )),
        _ => None,
    }
}

impl BodyLowerer<'_, '_> {
    fn check_mutable_view_target(
        &self,
        expression: &Expression,
        source: crate::SourceOrigin,
    ) -> Checked<()> {
        let mut cursor = expression;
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
                            self.context
                                .records
                                .get(ref_rec)
                                .map(|record| &record.shape),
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
                            self.context
                                .records
                                .get(ref_rec)
                                .map(|record| &record.shape),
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
                            self.context
                                .records
                                .get(ref_rec)
                                .map(|record| &record.shape),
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
        let member_name = path
            .last()
            .and_then(|member| member.as_str(self.context.syntax).rsplit("::").next());
        if let Some((access, structural_access)) = placed_access(&self.context, call) {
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
                || placed(
                    self.context.as_mut_or_defer(machine)?,
                    machine,
                    view_argument.type_reference,
                )? != Some(carrier)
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
                if borrow.access != access || place.result != Some(ValueType::record(schema)) {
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
                        access: source_access,
                        referent,
                    }) = self
                        .context
                        .records
                        .get(ref_rec)
                        .map(|record| &record.shape)
                    else {
                        return Err(fail());
                    };
                    if *referent != schema || *source_access != structural_access {
                        return Err(fail());
                    }
                    Expression {
                        source: borrowed.source,
                        call_context: None,
                        result: Some(ValueType::record(schema)),
                        kind: ExpressionKind::Referent(std::sync::Arc::new(borrowed)),
                    }
                }
            };
            let reference = self.context.intern_reference_record(
                machine,
                ValueType::record(carrier),
                structural_access,
            )?;
            return Ok(Some(Expression::new(
                ExpressionKind::EstablishAccessReference {
                    access,
                    place: std::sync::Arc::new(place),
                },
                Some(ValueType::record(reference)),
                source,
            )));
        }
        if self.context.views.is_empty() {
            return Ok(None);
        }
        let accessor_kind = match member_name {
            Some("read") if library_member(&self.context, path, LAYOUT, "read") => {
                Some(TerminalAccessorKind::Read)
            }
            Some("write") if library_member(&self.context, path, LAYOUT, "write") => {
                Some(TerminalAccessorKind::Write)
            }
            Some("take") if library_member(&self.context, path, LAYOUT, "take") => {
                Some(TerminalAccessorKind::Take)
            }
            Some("swap") if library_member(&self.context, path, LAYOUT, "swap") => {
                Some(TerminalAccessorKind::Swap)
            }
            _ => None,
        };
        if let Some(accessor_kind) = accessor_kind {
            let (borrow_argument, value_argument) = match accessor_kind {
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
            let ExpressionNode::Borrow(borrow) = expressions.expression(borrow_argument) else {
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
                ExpressionNode::Member(member_handle) => {
                    crate::SourceOrigin::of(expressions.member(*member_handle).member.source_span())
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
            let lowered_value = match value_argument {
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
                        )
                        .as_str()
                            == scalar.as_ref()
                    }),
                }
            });
            if !library_member(&self.context, &accessor.path, LAYOUT, "Accessor")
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
                    place: std::sync::Arc::new(place),
                    home: None,
                    window: None,
                },
            };
            let mut arguments = vec![argument];
            if let Some(value) = lowered_value {
                arguments.push(value);
            }
            return Ok(Some(Expression::new(
                ExpressionKind::Call {
                    callee: CallTarget::Boundary {
                        boundary,
                        installed_interrupt: None,
                    },
                    required_contract: None,
                    static_reach_binding: None,
                    static_reach_arguments: std::sync::Arc::from([]),
                    forwarded_binders: std::sync::Arc::from([]),
                    proof_arguments: std::sync::Arc::from([]),
                    arguments: std::sync::Arc::from(arguments),
                    designated: None,
                },
                result_type,
                source,
            )));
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
        let borrow_argument = Expression {
            source,
            call_context: None,
            result: target.result,
            kind: ExpressionKind::Borrow {
                access: language_core::ReferenceAccess::Mutable,
                place: std::sync::Arc::new(target),
                home: None,
                window: None,
            },
        };
        Ok(Some(crate::body::Statement::Evaluate {
            expression: Expression::new(
                ExpressionKind::Call {
                    callee: CallTarget::Boundary {
                        boundary,
                        installed_interrupt: None,
                    },
                    required_contract: None,
                    static_reach_binding: None,
                    static_reach_arguments: std::sync::Arc::from([]),
                    forwarded_binders: std::sync::Arc::from([]),
                    proof_arguments: std::sync::Arc::from([]),
                    arguments: std::sync::Arc::from([borrow_argument, value]),
                    designated: None,
                },
                None,
                source,
            ),
            discards_result: true,
        }))
    }

    pub(super) fn coerce_accessor_read_any(
        &mut self,
        expression: &mut Expression,
    ) -> Checked<bool> {
        self.coerce_accessor_read_inner(expression, None)
    }

    pub(super) fn coerce_accessor_read(
        &mut self,
        expression: &mut Expression,
        expected: ValueType,
    ) -> Checked<bool> {
        self.coerce_accessor_read_inner(expression, Some(expected))
    }

    fn coerce_accessor_read_inner(
        &mut self,
        expression: &mut Expression,
        expected: Option<ValueType>,
    ) -> Checked<bool> {
        let Some(ValueType::Record(leaf, ..)) = expression.result else {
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
                    expression.source,
                    "cannot copy a placed access view or accessor region by value",
                ));
            }
            return Ok(false);
        };
        let source = expression.source;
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
            expression,
            Expression::new(ExpressionKind::Zero, None, source),
        );
        let borrow_argument = Expression {
            source,
            call_context: None,
            result: place.result,
            kind: ExpressionKind::Borrow {
                access: language_core::ReferenceAccess::Shared,
                place: std::sync::Arc::new(place),
                home: None,
                window: None,
            },
        };
        *expression = Expression::new(
            ExpressionKind::Call {
                callee: CallTarget::Boundary {
                    boundary,
                    installed_interrupt: None,
                },
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: std::sync::Arc::from([]),
                forwarded_binders: std::sync::Arc::from([]),
                proof_arguments: std::sync::Arc::from([]),
                arguments: std::sync::Arc::from([borrow_argument]),
                designated: None,
            },
            result_type,
            source,
        );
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
    detached: &super::context::DetachedSideTableContext,
    pre: &PreExtractedViews,
    entry: MachineId,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    use terminal_psi::{
        StructuralPathQualification, StructuralPathSegment, StructuralTypeShape,
        TerminalAccessLifecycleExecution, TerminalAccessLifecycleOperation,
        TerminalAccessLifecyclePlan, TerminalAccessOwner, TerminalAccessProfileRequirement,
        TerminalAccessStorage,
    };

    if detached.access_lifecycles.is_empty() {
        return Ok(());
    }
    let malformed = |detail: &'static str| crate::publication::identity(entry, detail);
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    let result = (|| -> Checked<()> {
        let mut plans = Vec::with_capacity(detached.access_lifecycles.len());
        for (lifecycle_index, lifecycle) in detached.access_lifecycles.iter().enumerate() {
            let boundary_decl = module
                .boundary_machine(lifecycle.boundary)
                .ok_or_else(|| malformed("access lifecycle boundary was not published"))?;
            let crate::read::access_views::ReadAccessLifecycleTarget::Resident {
                extent_carrier,
                schema,
            } = lifecycle.target;
            let supply_ids = match &pre.lifecycle_profile_supplies[lifecycle_index] {
                Ok(ids) => ids,
                Err(message) => return Err(malformed(message)),
            };
            let mut profile_requirements = Vec::with_capacity(supply_ids.len());
            for &supply_id in supply_ids {
                let supply_declaration = module
                    .boundary_machine(supply_id)
                    .ok_or_else(|| malformed("profile supply boundary was not published"))?;
                profile_requirements.push(TerminalAccessProfileRequirement {
                    boundary: supply_id,
                    owner: supply_declaration.owner.clone(),
                    callable: supply_declaration.identity,
                });
            }
            if lifecycle.operation != TerminalAccessLifecycleOperation::View {
                return Err(malformed(
                    "only borrowed view lifecycles are supported on backing ranges",
                ));
            }
            let matched_view = detached
                .views
                .iter()
                .find(|view| view.schema == schema || view.carrier == schema);
            let storage_parameter = boundary_decl
                .structural_parameters
                .first()
                .ok_or_else(|| malformed("access lifecycle lost its backing parameter"))?;
            let extent_record = detached
                .records
                .get(extent_carrier)
                .ok_or_else(|| malformed("access lifecycle backing carrier is absent"))?;
            let StorageShape::Record(extent_fields) = &extent_record.shape else {
                return Err(malformed("access lifecycle backing is not a record"));
            };
            let granted = if let [granted] = storage_parameter.qualifications.as_slice() {
                *granted
            } else if let Some(region_field) = extent_fields
                .iter()
                .find(|field| field.identity.as_ref() == "region")
                && let Some(region_identity) =
                    module.structural_type(extent_carrier).and_then(|decl| {
                        let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
                            return None;
                        };
                        fields
                            .iter()
                            .find(|field| field.id == region_field.id)
                            .map(|field| field.identity)
                    })
            {
                let (region_domains, _) = StructuralPathQualification::select(
                    &storage_parameter.qualifications,
                    &storage_parameter.projected_qualifications,
                    &[StructuralPathSegment::Field(region_identity)],
                );
                let [granted] = region_domains.as_slice() else {
                    return Err(malformed(
                        "view lifecycle backing lost its unique Backed domain",
                    ));
                };
                *granted
            } else {
                return Err(malformed(
                    "view lifecycle backing lost its unique Backed domain",
                ));
            };
            let base = extent_fields
                .iter()
                .find(|field| field.identity.as_ref() == "base")
                .ok_or_else(|| malformed("access lifecycle extent has no base field"))?
                .id;
            let length = extent_fields
                .iter()
                .find(|field| field.identity.as_ref() == "length")
                .ok_or_else(|| malformed("access lifecycle extent has no length field"))?
                .id;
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
                    },
                    schema: view.schema,
                    image_fields: view.image_fields.clone(),
                    policy_identity,
                    policy_plan_machine_identity,
                    schema_identity,
                    placement: view.placement.clone(),
                });
            } else if lifecycle.operation == TerminalAccessLifecycleOperation::View
                && let Some(layout_row) = detached
                    .layout_storage_records
                    .iter()
                    .find(|row| row.record_id == schema)
            {
                let matching_entries = &pre.lifecycle_fixed_layouts[lifecycle_index];
                if matching_entries.is_empty() {
                    if !boundary_reachable_from_entry(module, entry, lifecycle.boundary) {
                        continue;
                    }
                    return Err(malformed(
                        "access lifecycle has no fixed layout realization",
                    ));
                }
                let schema_meta = detached.record_metadata.get(schema);
                let schema_identity_text = detached
                    .records
                    .get(schema)
                    .map(|rec| rec.identity.as_ref())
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
                    for (declaration_position, field_storage) in &layout_entry.field_storages {
                        let offset = match field_storage {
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
                        let field_name: std::sync::Arc<str> = schema_meta
                            .and_then(|meta| meta.field_names.get(*declaration_position as usize))
                            .map(std::sync::Arc::clone)
                            .unwrap_or_else(|| format!("field_{declaration_position}").into());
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
                        target: Some(layout_entry.target.clone()),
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
                left.target.as_ref().map(|target| target.target.as_ref()),
            )
                .cmp(&(
                    right.boundary,
                    right.target.as_ref().map(|target| target.target.as_ref()),
                ))
        });
        module.access.access_lifecycle_plans = plans;
        Ok(())
    })();
    module.identities = identities.build();
    result
}
