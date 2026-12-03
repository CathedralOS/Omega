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
        let reference = if application.lifetimes.is_empty() {
            let Closed::Type(reference) =
                lower.applied_arguments(owner, name, arguments, Lower::argument)?
            else {
                return Err(unserved("a member selector whose supplier is not a type"));
            };
            reference
        } else {
            let lifetimes = graph
                .names
                .span(application.lifetimes)
                .ok_or(unserved("a member selector lost its lifetime arguments"))?;
            lower.member_owner_at_lifetimes(owner, name, arguments, lifetimes)?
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

impl Lower<'_> {
    fn member_owner_at_lifetimes(
        &mut self,
        owner: SymbolHandle,
        name: &super::ProductOperandName,
        arguments: &[arena::Handle<super::ProductStaticOperand>],
        lifetimes: &[super::ProductOperandName],
    ) -> Formed<TypeReferenceHandle> {
        use crate::source_state::name::Identifier;
        use crate::source_state::product_operand::ProductRequestAuthors;
        use crate::source_state::type_identity::{
            declaration_lifetime_parameters, lifetime_parameter_identity,
        };
        use crate::source_state::types::TypeReferenceNode;

        let count = declaration_lifetime_parameters(self.program, owner)
            .ok_or(unserved(
                "a selected data owner without its lifetime telescope",
            ))?
            .len();
        if lifetimes.len() != count {
            return Err(Stop::Rejected(format!(
                "static type `{}` needs {count} lifetime arguments, received {}",
                name.text,
                lifetimes.len()
            )));
        }
        let mut supplier = None;
        let mut actuals = Vec::with_capacity(count);
        for lifetime in lifetimes {
            let formal = lifetime_parameter_identity(self.program, self.helper, &lifetime.text)
                .ok_or_else(|| {
                    Stop::Rejected(format!("undeclared Product lifetime `{}`", lifetime.text))
                })?;
            let origin = self
                .program
                .symbols
                .symbol_provenance_source_span(formal.declaration)
                .ok_or(unserved("a Product lifetime without its declaring scope"))?;
            let binding = self.environment.and_then(|environment| {
                environment.lifetimes.iter().find_map(|(_, binding)| {
                    (binding.parameter_owner == origin
                        && binding.parameter_ordinal as usize == formal.ordinal)
                        .then_some((environment, binding))
                })
            });
            let (scope, actual) = if let Some((environment, binding)) = binding {
                let scope = ProductRequestAuthors::new(self.program)
                    .resolve(binding.lexical_owner)
                    .map_err(Stop::Rejected)?;
                let actual = environment
                    .graph
                    .names
                    .try_get(binding.argument)
                    .ok_or(unserved(
                        "a Product lifetime binding lost its supplied argument",
                    ))?;
                lifetime_parameter_identity(self.program, scope, &actual.text).ok_or(unserved(
                    "a Product lifetime argument lost its supplying binder",
                ))?;
                (scope, actual.text.as_str())
            } else {
                (self.helper, lifetime.text.as_str())
            };
            if supplier
                .replace(scope)
                .is_some_and(|previous| previous != scope)
            {
                return Err(unserved(
                    "a Product lifetime tuple from different supplying scopes",
                ));
            }
            actuals.push(Identifier::generated(actual));
        }
        let parameters = self.program.declaration_type_parameters(owner).to_vec();
        let arguments = self.closed_arguments(&parameters, name, arguments, Lower::argument)?;
        let arguments = self
            .program
            .type_reference_table
            .insert_type_reference_handles(arguments);
        let reference = self.nominal(
            TypeReferenceNode::Generic {
                base_symbol: owner,
                base_name: Identifier::generated(&name.text),
                lifetime_arguments: actuals,
                arguments,
            },
            owner,
            name,
        );
        self.program
            .type_reference_table
            .retain_operand_lifetime_owner(
                reference,
                supplier.ok_or(unserved("a Product lifetime tuple lost its supplier"))?,
            )
            .map_err(unserved)?;
        Ok(reference)
    }
}
