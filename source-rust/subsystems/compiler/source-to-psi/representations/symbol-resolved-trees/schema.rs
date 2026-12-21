pub fn library_member_in_resolved(
    syntax: &syntax_trees::SyntaxTrees,
    resolved: &crate::side_table::ResolvedSideTable,
    path: &[syntax_trees::identifier::Identifier],
    module: &[&str],
    member: &str,
) -> bool {
    use language_core::bundled_files::BundledFile;
    use semantic_vocabulary::SourceLocator;
    let Some(expected_file) = BundledFile::from_core_module_components(module) else {
        return false;
    };
    let (alias, selected) = match path {
        [alias, selected] => {
            let spelling = alias.as_str(syntax);
            let qualifier = SourceLocator::alias_component(spelling).unwrap_or(spelling);
            (qualifier, selected.as_str(syntax))
        }
        [qualified] => {
            let Some(locator) = qualified.locator(syntax) else {
                return false;
            };
            if let Some(alias) = locator.alias {
                (alias, locator.declaration)
            } else if let Some(pair) = locator.direct_member() {
                pair
            } else {
                return false;
            }
        }
        _ => return false,
    };
    selected == member
        && resolved.bundled_file_for_alias(path[0].source_span().source_id, alias)
            == Some(expected_file)
}
pub fn format_schema_type_reference(
    syntax: &syntax_trees::SyntaxTrees,
    type_ref: syntax_trees::types::TypeReferenceHandle,
) -> String {
    use syntax_trees::types::TypeReferenceNode;
    if !type_ref.is_valid() {
        return String::new();
    }
    match syntax.type_references.type_reference(type_ref) {
        TypeReferenceNode::Named(name) => name.as_str(syntax).to_owned(),
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            let base = base_name.as_str(syntax).to_owned();
            let args = syntax.type_references.type_reference_handles(*arguments);
            if args.is_empty() {
                base
            } else {
                let formatted: Vec<String> = args
                    .iter()
                    .map(|&arg| format_schema_type_reference(syntax, arg))
                    .collect();
                format!("{base}<{}>", formatted.join(", "))
            }
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let base_str = format_schema_type_reference(syntax, *base_type);
            let domain_names: Vec<String> = syntax
                .type_references
                .constraints(*constraints)
                .iter()
                .map(|constraint| constraint.name.as_str(syntax).to_owned())
                .collect();
            if domain_names.is_empty() {
                base_str
            } else {
                format!("{base_str} in {}", domain_names.join(" + "))
            }
        }
        TypeReferenceNode::Reference {
            access, referee, ..
        } => {
            let prefix = match access {
                language_core::ReferenceAccess::Shared => "@",
                language_core::ReferenceAccess::Mutable => "@mutable ",
                language_core::ReferenceAccess::WriteOnly => "@write ",
            };
            format!("{prefix}{}", format_schema_type_reference(syntax, *referee))
        }
        TypeReferenceNode::Slice { element_type, .. } => {
            format!("[{}]", format_schema_type_reference(syntax, *element_type))
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
            ..
        } => {
            format!(
                "[{}; {length:?}]",
                format_schema_type_reference(syntax, *element_type)
            )
        }
        TypeReferenceNode::Unit => "()".to_owned(),
        other @ (TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)) => format!("{other:?}"),
    }
}
