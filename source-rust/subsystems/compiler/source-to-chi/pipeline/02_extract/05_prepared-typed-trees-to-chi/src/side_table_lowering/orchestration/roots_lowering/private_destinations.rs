// Resolve a private destination while the nominal source symbols, exact
// policy application and target layout are all available together.
use super::*;
use chi_internal::handoff::PrivateDestination;
use language_core::bundled_files::BundledFile;
use prepared_source::side_table::PreparedFixedLayoutEntry;
use symbol_resolved_trees::side_table::SymbolId;
use syntax_trees::item::Item;

pub(super) fn demands(
    context: &SideTableContext<'_>,
    entry: &PreparedFixedLayoutEntry,
) -> Result<Vec<PrivateDestination>, &'static str> {
    let mut result = Vec::new();
    if entry.private_fields.is_empty() || context.interrupt_applications.is_empty() {
        return Ok(result);
    }
    let sources = context
        .sources
        .ok_or("private destination has no selected sources")?;
    let syntax = context.syntax;
    let resolved = context.resolved;
    let item = |symbol| {
        context
            .item_for_symbol(symbol)
            .map(|handle| syntax.items.item(handle))
    };
    let mut fields = entry.private_fields.clone();
    fields.sort_by_key(|field| field.slot_symbol_id);
    for group in fields.chunk_by(|l, r| l.slot_symbol_id == r.slot_symbol_id) {
        let field = &group[0];
        let selection = field
            .selection
            .ok_or("interrupt layout requires an unconditional resolved private placement")?;
        if group.iter().any(|f| f.selection != Some(selection)) {
            return Err("interrupt slot fragments have different placement declarations");
        }
        let Some(Item::Machine(place)) = item(selection.placement_machine) else {
            return Err("private placement lost its exact machine");
        };
        let Some(Item::Machine(reflect)) = item(selection.reflection_machine) else {
            return Err("private callback lost its reflection machine");
        };
        if sources.bundled_core_file(place.name.source_span().source_id)
            != Some(BundledFile::CoreLayout)
            || !matches!(
                place.name.as_str(syntax),
                "layout_plan_place_private" | "layout_plan_place_private_field"
            )
            || sources.bundled_core_file(reflect.name.source_span().source_id)
                != Some(BundledFile::CoreReflect)
            || reflect.name.as_str(syntax) != "callable"
        {
            return Err(
                "private placement requires the selected core layout and reflection operations",
            );
        }
        let Some(Item::Conformance(slot)) = item(field.slot_symbol_id) else {
            return Err("private placement does not select a conformance");
        };
        let owner = SymbolId::new(field.slot_symbol_id)
            .and_then(|id| resolved.conformance_trait(id))
            .and_then(|id| context.trait_definition(id))
            .ok_or("private slot lost its declaring trait")?;
        let &[record, policy, _] = syntax
            .type_references
            .type_reference_handles(slot.trait_arguments)
        else {
            return Err("private callback has an incomplete application");
        };
        let symbol = |reference| {
            resolved
                .type_symbol(context.dense_index, reference)
                .map(|sym| sym.raw())
        };
        if sources.bundled_core_file(owner.name.source_span().source_id)
            != Some(BundledFile::CoreLayout)
            || owner.name.as_str(syntax) != "PrivateCallbackSlot"
            || symbol(record) != Some(entry.value_symbol_id)
            || symbol(policy) != Some(entry.policy_symbol_id)
            || !slot.type_parameters.is_empty()
            || !entry.policy_const_args.is_empty()
        {
            return Err("private slot does not belong to this closed record and layout");
        }
        let (declaring, ordinal) = SymbolId::new(selection.member)
            .and_then(|s| resolved.trait_method(s))
            .ok_or("private callback must select a requirement")?;
        let declaring_trait = context
            .trait_definition(declaring)
            .ok_or("missing callback declaration")?;
        let receiver = SymbolId::new(selection.receiver).ok_or("invalid receiving trait")?;
        let definition = context
            .trait_definition(receiver)
            .ok_or("missing callback receiver")?;
        if !definition.is_boundary || !context.trait_satisfies(receiver, declaring) {
            return Err("private slot has no matching boundary receiver");
        }
        let signature = *syntax
            .items
            .state_signatures(declaring_trait.machines)
            .get(ordinal as usize)
            .ok_or("private slot lost its exact requirement")?;
        let method = syntax.items.state_signature(signature).name.as_str(syntax);
        let requirement = format!("{}::{method}", definition.name.as_str(syntax));
        let alias = slot
            .alias
            .as_ref()
            .ok_or("private slot requires a named implementation")?;
        let coordinate = |span, name: &str| {
            use crate::side_table_lowering::declaration_identities::{
                declaration_identity, source_path,
            };
            source_path(sources, span, name)
                .and_then(|(source, path)| declaration_identity(source, &path))
                .map_err(|_| "private destination has no portable declaration identity")
        };
        let declaration = coordinate(alias.source_span(), alias.as_str(syntax))?;
        let callback = coordinate(definition.name.source_span(), &requirement)?;
        let mut placements = group.iter().map(|f| f.placement).collect::<Vec<_>>();
        placements.sort_by_key(layout_plans::layout_placement_sort_key);
        result.push(PrivateDestination {
            declaration,
            callback,
            requirement,
            placements,
        });
    }
    Ok(result)
}
