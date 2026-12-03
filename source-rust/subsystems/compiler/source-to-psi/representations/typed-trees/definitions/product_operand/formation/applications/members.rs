//! Resolve a reflected Product member in its complete data application.

use super::{
    Closed, Formed, Lower, ProductStaticOperandGraph, Stop, SymbolHandle, SymbolKind,
    TypeReferenceHandle, TypedTrees, unserved,
};

/// The declaration-only part of a member selector. Arguments stay in this
/// graph and are checked against the selected owner's parameter telescope.
pub fn selected_member_path(graph: &ProductStaticOperandGraph) -> Result<String, &'static str> {
    let head = graph
        .operands
        .try_get(graph.root)
        .ok_or("a member selector lost its owner")?;
    let application = graph
        .applications
        .try_get(head.application)
        .ok_or("a member selector lost its owner application")?;
    let member = graph
        .operands
        .try_get(application.member)
        .ok_or("an applied owner must select its case or field")?;
    if head.integer.is_some()
        || head.projection.is_some()
        || head.structural_type.is_valid()
        || member.application.is_valid()
        || member.integer.is_some()
        || member.projection.is_some()
        || member.structural_type.is_valid()
    {
        return Err(
            "a member selector requires a data application followed by its case or field path",
        );
    }
    let owner_names = graph
        .names
        .span(head.path)
        .ok_or("a member selector lost its owner path")?;
    let member_names = graph
        .names
        .span(member.path)
        .ok_or("a member selector lost its member path")?;
    if owner_names.is_empty() || member_names.is_empty() {
        return Err("a member selector has an empty owner or member path");
    }
    Ok(owner_names
        .iter()
        .chain(member_names)
        .map(|name| name.text.as_str())
        .collect::<Vec<_>>()
        .join("::"))
}

/// Prepare the closed data occurrence that supplies a deferred Product member.
/// The same operand lowering checks each argument against the data telescope
/// as it does for nominal types nested in Product provider requests.
pub fn prepare_member_owner(
    program: &mut TypedTrees,
    graph: &ProductStaticOperandGraph,
    environment: Option<&super::ProductStaticEnvironment>,
    author: SymbolHandle,
    occurrence: source_text::SourceSpan,
) -> Result<TypeReferenceHandle, String> {
    let mut prepare = || -> Formed<TypeReferenceHandle> {
        let root = graph
            .operands
            .try_get(graph.root)
            .ok_or(unserved("a member selector without its data owner"))?;
        let application = graph
            .applications
            .try_get(root.application)
            .ok_or(unserved("a member selector without its data application"))?;
        if !application.lifetimes.is_empty() {
            return Err(unserved("a Product owner with explicit lifetime arguments"));
        }
        let names = graph
            .names
            .span(root.path)
            .ok_or(unserved("a member selector without its owner path"))?;
        let name = names
            .last()
            .ok_or(unserved("a member selector with an empty owner path"))?;
        let path = names
            .iter()
            .map(|part| part.text.as_str())
            .collect::<Vec<_>>()
            .join("::");
        let source = crate::source_state::product_operand::ProductSourceLookups::new(program);
        let mut lower = Lower {
            program,
            graph,
            source: Some(&source),
            environment,
            helper: author,
            selecting_operand: occurrence,
            nodes: 0,
        };
        let owner = lower.symbol(name, &path, SymbolKind::Data)?;
        let arguments = graph.static_arguments.span_or_empty(application.arguments);
        let Closed::Type(reference) =
            lower.applied_arguments(owner, name, arguments, Lower::argument)?
        else {
            return Err(unserved("a member selector whose supplier is not a type"));
        };
        if !crate::source_state::data_applications::prepare(lower.program, reference)
            .map_err(Stop::Rejected)?
        {
            return Err(unserved("a member selector with an open data application"));
        }
        Ok(reference)
    };
    prepare().map_err(|stop| match stop {
        Stop::Open => {
            "a Product member query needs its helper's closed static environment".to_owned()
        }
        Stop::Unserved(reason) => format!("no product route yet: {reason}"),
        Stop::Rejected(reason) => reason,
    })
}
