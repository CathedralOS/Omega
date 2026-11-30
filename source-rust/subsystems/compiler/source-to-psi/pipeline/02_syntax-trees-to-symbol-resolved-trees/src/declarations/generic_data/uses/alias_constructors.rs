/*
    Infer a qualified alias constructor from its complete expected application.
    The alias is never a nominal carrier or owner of synthetic case symbols.
*/

use super::super::{Instantiation, SyntaxTrees, TypeReferenceHandle};
use crate::resolution::declarations::declaration_selection::ConstantSelection;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{DataMember, ItemHandle};

pub(super) struct AliasConstructor {
    pub template: ItemHandle,
    pub case: Option<Identifier>,
    pub application: TypeReferenceHandle,
    pub carrier: Identifier,
}

pub(super) fn select(
    syntax: &mut SyntaxTrees,
    selection: Option<&ConstantSelection<'_>>,
    expected: TypeReferenceHandle,
    instance: &Instantiation,
    authored: &Identifier,
    payload_free: bool,
) -> Option<AliasConstructor> {
    let selection = selection?;
    let crate::resolution::declarations::constructor_aliases::SelectedAlias {
        carrier,
        case,
        declaration,
    } = crate::resolution::declarations::constructor_aliases::selected(
        syntax, selection, expected, authored,
    )?;
    let template = syntax.root_item(instance.template).as_data()?;
    if let Some(case) = &case {
        let mut variants = syntax
            .items
            .data_members(template.members)
            .iter()
            .filter_map(|member| {
                if let DataMember::Variant(variant) = member {
                    (variant.name.as_str(syntax) == case.as_str(syntax)).then_some(variant)
                } else {
                    None
                }
            });
        let variant = variants.next()?;
        if variants.next().is_some() || (payload_free && !variant.payload.is_empty()) {
            return None;
        }
    } else if payload_free {
        return None;
    }
    let lookup = selection.data_lookup_path_for_declaration(syntax, &template.name, &carrier)?;
    let lookup = lookup.rsplit_once("::").map_or_else(
        || instance.synthetic_name.clone(),
        |(prefix, _)| format!("{prefix}::{}", instance.synthetic_name),
    );
    let application =
        syntax
            .type_references
            .alias_use_at(expected, declaration, carrier.clone())?;
    Some(AliasConstructor {
        template: instance.template,
        case,
        application,
        carrier: Identifier::new(lookup, carrier.source_span()),
    })
}
