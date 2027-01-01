// Extraction of auxiliary Stage 06 checking forms (`ExtractedDeclarationFormProgram`)
// for primary-file declarations not covered by monomorphized runtime machines.

use super::*;
use chi_internal::handoff::{ExtractedDeclarationForm, ExtractedDeclarationFormProgram};

mod callback_templates;
mod carrier_family;
mod const_and_provider_forms;
mod width_and_layout;

pub(super) struct DeclarationFormsScope<'a> {
    pub(super) input: SideTableLoweringInput<'a>,
    pub(super) target: SideTableTarget<'a>,
    pub(super) root_items: &'a [syntax_trees::item::ItemHandle],
    pub(super) primary_generic_machines: &'a [(usize, syntax_trees::item::ItemHandle)],
    pub(super) user_sources: &'a [source_text::SourceId],
    pub(super) primary_source_id: Option<source_text::SourceId>,
    pub(super) entry_id: MachineId,
}

impl<'a> DeclarationFormsScope<'a> {
    pub(super) fn is_primary_source(&self, sid: source_text::SourceId) -> bool {
        if !self.user_sources.is_empty() {
            self.user_sources.contains(&sid)
        } else {
            self.primary_source_id == Some(sid)
        }
    }

    pub(super) fn new_context(&self) -> SideTableContext<'a> {
        let mut context = SideTableContext::new(
            self.input.syntax,
            self.input.dense_index,
            self.input.resolved,
            self.input.typed,
            self.input.prepared,
        );
        for &root_h in self.root_items {
            if let Some(sym) = self
                .input
                .resolved
                .item_symbol(self.input.dense_index, root_h)
            {
                context.bind_symbol_item(sym.raw(), root_h);
            }
        }
        context
    }
}

pub fn extract_side_table_declaration_forms(
    input: SideTableLoweringInput<'_>,
    target: SideTableTarget<'_>,
) -> Checked<Vec<ExtractedDeclarationForm>> {
    extract_side_table_declaration_forms_for_sources(input, target, &[])
}

pub fn extract_side_table_declaration_forms_for_sources(
    input: SideTableLoweringInput<'_>,
    target: SideTableTarget<'_>,
    user_sources: &[source_text::SourceId],
) -> Checked<Vec<chi_internal::handoff::ExtractedDeclarationForm>> {
    use syntax_trees::item::{Item, TypeParameterKind};

    if !input.resolved.is_ok() || !input.typed.is_ok() || !input.prepared.is_ok() {
        return Ok(Vec::new());
    }

    let root_items: &[syntax_trees::item::ItemHandle] = &input.syntax.roots.items;
    let primary_source_id = input
        .entry_specialization
        .and_then(|spec| input.prepared.specs.get(spec.zero_based_index()))
        .and_then(|entry| {
            root_items.iter().find_map(|&handle| {
                let sym = input.resolved.item_symbol(input.dense_index, handle)?;
                if sym.raw() != entry.declaration_symbol_id {
                    return None;
                }
                match input.syntax.items.item(handle) {
                    Item::Machine(machine) => Some(machine.name.source_span().source_id),
                    _ => None,
                }
            })
        })
        .or_else(|| {
            let syntax_source_id = input.syntax.source_id;
            let owns = root_items
                .iter()
                .any(|&handle| match input.syntax.items.item(handle) {
                    Item::Machine(m) => m.name.source_span().source_id == syntax_source_id,
                    Item::Data(d) => d.name.source_span().source_id == syntax_source_id,
                    Item::Const(c) => c.name.source_span().source_id == syntax_source_id,
                    _ => false,
                });
            if owns {
                Some(syntax_source_id)
            } else {
                root_items
                    .iter()
                    .find_map(|&handle| match input.syntax.items.item(handle) {
                        Item::Machine(m) => Some(m.name.source_span().source_id),
                        Item::Data(d) => Some(d.name.source_span().source_id),
                        Item::Const(c) => Some(c.name.source_span().source_id),
                        _ => None,
                    })
            }
        });

    let primary_sid = primary_source_id;
    let is_primary_source = |sid: source_text::SourceId| -> bool {
        if !user_sources.is_empty() {
            user_sources.contains(&sid)
        } else {
            primary_sid == Some(sid)
        }
    };
    if user_sources.is_empty() && primary_sid.is_none() {
        return Ok(Vec::new());
    }

    // Fast-path scan: check whether primary file has any standing-requires data + const,
    // or any generic machine with const type parameters.
    let mut has_primary_const = false;
    let mut has_data_with_requires = false;
    let mut has_primary_conformance = false;
    let mut primary_generic_machines: Vec<(usize, syntax_trees::item::ItemHandle)> = Vec::new();

    for (idx, &handle) in root_items.iter().enumerate() {
        match input.syntax.items.item(handle) {
            Item::Const(const_def) => {
                if is_primary_source(const_def.name.source_span().source_id) {
                    has_primary_const = true;
                }
            }
            Item::Data(data_def) => {
                if !data_def.requires_facts.is_empty() {
                    has_data_with_requires = true;
                }
            }
            Item::Conformance(conformance) => {
                let conf_source = conformance
                    .alias
                    .as_ref()
                    .unwrap_or(&conformance.trait_name)
                    .source_span()
                    .source_id;
                if is_primary_source(conf_source) {
                    has_primary_conformance = true;
                }
            }
            Item::Machine(machine_def)
                if is_primary_source(machine_def.name.source_span().source_id)
                    && !machine_def.type_parameters.is_empty()
                    && input
                        .syntax
                        .items
                        .type_parameters(machine_def.type_parameters)
                        .iter()
                        .any(|tp| {
                            matches!(
                                tp.kind,
                                TypeParameterKind::Const { .. } | TypeParameterKind::Type
                            )
                        }) =>
            {
                primary_generic_machines.push((idx, handle));
            }
            Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => {}
        }
    }

    if !(has_primary_const && has_data_with_requires)
        && primary_generic_machines.is_empty()
        && !has_primary_conformance
    {
        return Ok(Vec::new());
    }

    let scope = DeclarationFormsScope {
        input,
        target,
        root_items,
        primary_generic_machines: &primary_generic_machines,
        user_sources,
        primary_source_id: primary_sid,
        entry_id: MachineId::new(1).expect("entry machine id"),
    };

    let mut forms = Vec::new();
    width_and_layout::lower_width_and_layout_forms(&scope, &mut forms)?;
    carrier_family::lower_open_carrier_family_forms(&scope, &mut forms)?;
    callback_templates::lower_open_callback_template_forms(&scope, &mut forms);
    const_and_provider_forms::lower_open_enum_const_and_provider_forms(&scope, &mut forms);
    const_and_provider_forms::lower_const_standing_requires_forms(
        &scope,
        has_primary_const,
        has_data_with_requires,
        &mut forms,
    )?;

    Ok(forms)
}
