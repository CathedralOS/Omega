/*
    Declaration-owned type normalization before nominal synthesis.

    Alias expansion and const callable classification share the existing
    lexical header walk. Both need the selected namespace before constant
    discovery; a requirement path must not enter scalar const evaluation.

    Source application rows retain the alias telescope independently from the
    ordinary type replacing it. This stage forms no checked admission receipt.
*/

use super::callable_signatures::SignatureInputs;
use super::declaration_selection::{ConstantSelection, GenericParameterRole, RootHeaders};
use arena::HandleSpan;
use diagnostics::Diagnostic;
use source_text::SourceSpan;
use symbols::SymbolKind;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{Item, TypeAliasDefinition, TypeParameterKind};
use syntax_trees::types::{TypeAliasApplicationOrigin, TypeReferenceHandle, TypeReferenceNode};

mod bindings;

mod static_operands;

struct Expansion<'a, 'base> {
    selection: &'a ConstantSelection<'base>,
    /* The forest's root headers, indexed once for every name this pass reads. */
    headers: RootHeaders,
    nested_data: bool,
    active: Vec<SourceSpan>,
    supplied: Vec<TypeReferenceHandle>,
}

impl Expansion<'_, '_> {
    fn reference(
        &mut self,
        syntax: &mut SyntaxTrees,
        mut reference: TypeReferenceHandle,
        bound: &[String],
    ) -> Result<(), Diagnostic> {
        loop {
            if !reference.is_valid() || self.supplied.contains(&reference) {
                return Ok(());
            }
            let mut cached_head_info = None;
            if !self.nested_data {
                match syntax.type_references.type_reference(reference) {
                    TypeReferenceNode::Reference { referee, .. } => {
                        reference = *referee;
                        continue;
                    }
                    TypeReferenceNode::FixedArray { element_type, .. }
                    | TypeReferenceNode::Slice { element_type } => {
                        reference = *element_type;
                        continue;
                    }
                    TypeReferenceNode::SomeOpening(_) => return Ok(()),
                    TypeReferenceNode::Named(name) => {
                        let name_str = name.as_str(syntax);
                        if bound.iter().any(|b| b == name_str) {
                            return Ok(());
                        }
                        let (declaration, parameters) =
                            self.selection
                                .type_reference_head_info(syntax, &self.headers, name);
                        if declaration.is_none() && parameters.is_none() {
                            return Ok(());
                        }
                        cached_head_info = Some((declaration, parameters));
                    }
                    _ => {}
                }
            }
            let node = syntax.type_references.type_reference(reference).clone();
            if let TypeReferenceNode::ConstructorCarrier(path) = node {
                let carrier = super::static_type_arguments::constructor_carrier(
                    syntax,
                    self.selection,
                    &self.headers,
                    *path,
                )?;
                let node = syntax.type_references.type_reference(carrier).clone();
                syntax
                    .type_references
                    .replace_type_reference(reference, node);
                continue;
            }
            if self.nested_data
                && !syntax
                    .type_references
                    .nested_data_application_origin(reference)
                    .is_valid()
                && let Some(formed) =
                    super::nested_data_types::form(syntax, self.selection, &self.headers, &node)?
            {
                let authored = syntax.type_references.insert(node);
                syntax
                    .type_references
                    .replace_type_reference(reference, formed);
                syntax
                    .type_references
                    .retain_nested_data_application_origin(reference, authored);
                continue;
            }
            let (head, lifetimes, mut arguments) = match &node {
                TypeReferenceNode::Named(name) => (Some(name.clone()), Vec::new(), Vec::new()),
                TypeReferenceNode::Generic {
                    base_name,
                    lifetime_arguments,
                    arguments,
                } => (
                    Some(base_name.clone()),
                    lifetime_arguments.clone(),
                    if arguments.is_empty() {
                        Vec::new()
                    } else {
                        syntax
                            .type_references
                            .type_reference_handles(*arguments)
                            .to_vec()
                    },
                ),
                _ => (None, Vec::new(), Vec::new()),
            };
            if let Some(head) = head.filter(|head| {
                cached_head_info.is_some() || {
                    let head_str = head.as_str(syntax);
                    !bound.iter().any(|name| name == head_str)
                }
            }) {
                let (declaration, parameters) = cached_head_info.unwrap_or_else(|| {
                    self.selection
                        .type_reference_head_info(syntax, &self.headers, &head)
                });
                if let Some(parameters) = parameters {
                    let public = parameters
                        .iter()
                        .filter(|&&role| role != GenericParameterRole::PackageWitness);
                    let is_opening = |argument: &TypeReferenceHandle| {
                        matches!(
                            syntax.type_references.type_reference(*argument),
                            TypeReferenceNode::SomeOpening(_)
                        )
                    };
                    if arguments.iter().any(is_opening) {
                        super::declaration_selection::package_opening_positions(
                            syntax,
                            &head,
                            &parameters,
                            &arguments,
                        )?;
                        arguments.retain(|argument| !is_opening(argument));
                    } else if parameters.contains(&GenericParameterRole::PackageWitness) {
                        let expected = public.clone().count();
                        if arguments.len() != expected {
                            return Err(Diagnostic::error(format!(
                                "public argument count for package `{}` is {expected}, received {} (each value chooses its own `some` witnesses)",
                                head.as_str(syntax), arguments.len()
                            ))
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::PackageArgumentCountMismatch,
                            )
                            .with_source_span(head.source_span()));
                        }
                    }
                    for (argument, role) in arguments.iter().zip(public) {
                        if *role == GenericParameterRole::Type
                            || matches!(
                                syntax.type_references.type_reference(*argument),
                                TypeReferenceNode::ConstExpression(_)
                            )
                        {
                            self.reference(syntax, *argument, bound)?;
                        }
                    }
                }
                if let Some(declaration) = declaration {
                    return self.application(
                        syntax,
                        reference,
                        &head,
                        declaration,
                        &lifetimes,
                        &arguments,
                        bound,
                    );
                }
            }
            match node {
                TypeReferenceNode::ConstExpression(expression) => {
                    self.expression_static_operands(syntax, expression, bound)?
                }
                TypeReferenceNode::StaticSelection(mut selection) => {
                    self.static_arguments(syntax, std::slice::from_mut(&mut selection), bound)?;
                    syntax.type_references.replace_type_reference(
                        reference,
                        TypeReferenceNode::StaticSelection(selection),
                    );
                }
                TypeReferenceNode::Reference { referee, .. } => {
                    reference = referee;
                    continue;
                }
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    self.reference(syntax, base_type, bound)?;
                    if !constraints.is_empty()
                        && syntax.type_references.constraints(constraints).iter().any(
                            |constraint| {
                                matches!(
                                    constraint,
                                    syntax_trees::types::TypeConstraintNode::Domain(domain)
                                        if !domain.arguments.is_empty()
                                )
                            },
                        )
                    {
                        let constraints = syntax.type_references.constraints(constraints).to_vec();
                        for constraint in constraints {
                            if let syntax_trees::types::TypeConstraintNode::Domain(domain) =
                                constraint
                                && !domain.arguments.is_empty()
                            {
                                let arguments = syntax
                                    .type_references
                                    .type_reference_handles(domain.arguments)
                                    .to_vec();
                                self.domain_arguments(
                                    syntax,
                                    base_type,
                                    &domain.name,
                                    &arguments,
                                    bound,
                                )?;
                            }
                        }
                    }
                }
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type } => {
                    reference = element_type;
                    continue;
                }
                TypeReferenceNode::Callable { signature } => {
                    let signature = syntax.items.state_signature(signature).clone();
                    let mut callable_bound = bound.to_vec();
                    self.signature(syntax, &signature, &mut callable_bound)?;
                    only_proof_binders(syntax, &signature)?;
                }
                _ => {}
            }
            return Ok(());
        }
    }

    fn domain_arguments(
        &mut self,
        syntax: &mut SyntaxTrees,
        carrier: TypeReferenceHandle,
        name: &Identifier,
        arguments: &[TypeReferenceHandle],
        bound: &[String],
    ) -> Result<(), Diagnostic> {
        let type_indices = if let Some(family) =
            self.selection
                .domain_family_on_type(syntax, &self.headers, name, carrier)
        {
            super::generic_data::domain_index_telescope(syntax, family)
                .0
                .into_iter()
                .map(|parameter| matches!(parameter.kind, TypeParameterKind::Type))
                .collect::<Vec<_>>()
        } else {
            self.selection
                .generic_parameter_roles_in(syntax, &self.headers, name, &[SymbolKind::Domain])
                .unwrap_or_default()
                .into_iter()
                .map(|role| role == GenericParameterRole::Type)
                .collect()
        };
        for (argument, is_type) in arguments.iter().zip(type_indices) {
            if is_type {
                self.reference(syntax, *argument, bound)?;
            }
        }
        Ok(())
    }

    fn application(
        &mut self,
        syntax: &mut SyntaxTrees,
        reference: TypeReferenceHandle,
        name: &Identifier,
        declaration: SourceSpan,
        lifetimes: &[Identifier],
        arguments: &[TypeReferenceHandle],
        _bound: &[String],
    ) -> Result<(), Diagnostic> {
        let (forest, alias) = self
            .selection
            .alias_body(declaration)
            .and_then(|body| body.declaration(declaration))
            .ok_or_else(|| {
                Diagnostic::error(
                    "internal compiler error: selected type alias is missing its body",
                )
                .with_source_span(name.source_span())
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid)
            })?;
        if alias.lifetime_parameters.len() != lifetimes.len()
            || alias.type_parameters.count() as usize != arguments.len()
        {
            return Err(Diagnostic::error(
                "type alias application does not supply its complete declared telescope",
            )
            .with_source_span(name.source_span())
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid));
        }
        if self.active.contains(&declaration) {
            return Err(Diagnostic::error(
                "transparent type alias expansion contains a recursive declaration cycle",
            )
            .with_source_span(name.source_span())
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid));
        }
        let bindings::Expansion {
            expanded,
            supplied_copies,
            declaration_references,
        } = bindings::instantiate(
            syntax,
            forest,
            alias,
            arguments,
            lifetimes,
            name.source_span(),
        )?;
        let authored = syntax.type_references.type_reference(reference).clone();
        let raw = syntax.type_references.insert(authored);
        let scoped = syntax
            .type_references
            .nested_data_application_origin(reference);
        if scoped.is_valid() {
            syntax
                .type_references
                .retain_nested_data_application_origin(raw, scoped);
        }
        syntax
            .type_references
            .retain_copied_operand_owner(reference, raw);
        self.active.push(declaration);
        let prior_supplied = self.supplied.len();
        self.supplied.extend_from_slice(arguments);
        self.supplied.extend(supplied_copies);
        let result = if alias.type_parameters.is_empty() {
            self.reference(syntax, expanded, &[])
        } else {
            let bound = forest
                .items
                .type_parameters(alias.type_parameters)
                .iter()
                .map(|parameter| parameter.name.as_str(forest).to_owned())
                .collect::<Vec<_>>();
            self.reference(syntax, expanded, &bound)
        };
        self.supplied.truncate(prior_supplied);
        self.active.pop();
        result?;
        syntax
            .type_references
            .replace_type_occurrence(reference, expanded);
        let mut definition_references = definition_reference_spans(forest, alias);
        definition_references.extend(declaration_references);
        syntax
            .type_references
            .retain_type_alias_application(TypeAliasApplicationOrigin {
                instance: reference,
                application: raw,
                declaration,
                definition_references,
            });
        Ok(())
    }
}

/*
    These are lexical references in the original declaration, not rendered
    identities. Supplied actuals carry their own distinct source occurrences.
*/
fn definition_reference_spans(
    forest: &SyntaxTrees,
    alias: &TypeAliasDefinition,
) -> Vec<SourceSpan> {
    let parameters = forest.items.type_parameters(alias.type_parameters);
    let mut positions = Vec::new();
    super::generic_data::collect_type_positions(
        forest,
        alias.authored_expansion,
        &mut positions,
        true,
    );
    let mut references = Vec::new();
    for position in positions {
        let name = match forest.type_references.type_reference(position) {
            TypeReferenceNode::Named(name) => Some(name),
            TypeReferenceNode::Generic { base_name, .. } => Some(base_name),
            TypeReferenceNode::FixedArray {
                length: syntax_trees::types::FixedArrayLength::ConstParameter(name),
                ..
            } => Some(name),
            _ => None,
        };
        if let Some(name) = name {
            let name_str = name.as_str(forest);
            let span = name.source_span();
            if !parameters
                .iter()
                .any(|parameter| parameter.name.as_str(forest) == name_str)
                && !references.contains(&span)
            {
                references.push(span);
            }
        }
    }
    references
}

/*
    Run before generic-data applications are demanded. Re-entry is idempotent:
    only authored alias heads expand, while retained application rows are not
    themselves traversal roots.

*/
pub(super) fn normalize(
    syntax: &mut SyntaxTrees,
    selection: &ConstantSelection<'_>,
) -> Result<(), Vec<Diagnostic>> {
    super::type_equations::normalize_applied_operands(syntax).map_err(|error| vec![error])?;
    let nested_data = super::nested_data_types::has_candidates(syntax, selection);
    if !nested_data && !needs_normalization(syntax, selection) {
        return Ok(());
    }
    let has_unexpanded_alias = syntax.root_items().any(|item| {
        matches!(
            item,
            Item::TypeAlias(alias) if alias.expansion == alias.authored_expansion
        )
    });
    let templates = has_unexpanded_alias.then(|| {
        syntax.share_pages();
        syntax.clone()
    });
    let root_handles = syntax.root_item_handles().to_vec();
    let mut expansion = Expansion {
        selection,
        headers: RootHeaders::of(syntax),
        nested_data,
        active: Vec::new(),
        supplied: Vec::new(),
    };
    let mut bound = Vec::new();
    for handle in root_handles {
        let mut item = templates
            .as_ref()
            .unwrap_or(syntax)
            .root_item(handle)
            .clone();
        if let Item::TypeAlias(alias) = &mut item {
            if alias.expansion == alias.authored_expansion {
                let templates = templates
                    .as_ref()
                    .expect("unexpanded type alias captured template snapshot");
                let (working, _) = syntax.instantiate_type_reference_from(
                    templates,
                    alias.authored_expansion,
                    &[],
                    &[],
                    &[],
                    &[],
                );
                alias.expansion = working;
                syntax.items.replace_item(handle, item.clone());
            }
            if let Item::TypeAlias(alias) = &item {
                mark_header_references(syntax, alias.authored_expansion);
            }
        }
        bound.clear();
        if let Err(error) = expansion.item(syntax, handle, &item, &mut bound) {
            return Err(vec![error]);
        }
        if let Item::TypeAlias(alias) = item {
            mark_header_references(syntax, alias.expansion);
        }
    }
    Ok(())
}

fn needs_normalization(syntax: &SyntaxTrees, selection: &ConstantSelection<'_>) -> bool {
    selection.has_aliases()
        || syntax
            .type_references
            .iter_type_references()
            .any(|(_, node)| matches!(node, TypeReferenceNode::ConstructorCarrier(_)))
        || syntax.expressions.iter_expressions().any(|(_, node)| matches!(node,
            syntax_trees::expression::ExpressionNode::Name { application: Some(application), .. } if application.member.is_valid()))
        || syntax.items.type_parameter_entries().any(|parameter| {
            if matches!(parameter.kind, TypeParameterKind::SomeType) {
                return true;
            }
            let TypeParameterKind::Const { type_reference } = parameter.kind else {
                return false;
            };
            match syntax.type_references.type_reference(type_reference) {
                TypeReferenceNode::StaticSelection(_) => true,
                TypeReferenceNode::Named(name)
                | TypeReferenceNode::Generic {
                    base_name: name, ..
                } => {
                    name.as_str(syntax).contains("::")
                        || selection
                            .type_declaration_kind(syntax, name)
                            .is_ok_and(|kind| kind == Some(SymbolKind::Trait))
                }
                _ => false,
            }
        })
        || selection.retained_base().is_some_and(|base| {
            base.tables
                .declarations
                .data_type_parameters
                .iter()
                .any(|(_, parameter)| {
                    matches!(
                        parameter.kind,
                        crate::source_resolved::data::TypeParameterKind::SomeType
                    )
                })
        })
}

fn mark_header_references(syntax: &mut SyntaxTrees, root: TypeReferenceHandle) {
    let mut pending = vec![root];
    let mut seen = crate::tables::HandleSet::new();
    let mut references = Vec::new();
    while let Some(root) = pending.pop() {
        if !seen.insert(root) {
            continue;
        }
        references.clear();
        super::generic_data::collect_type_positions(syntax, root, &mut references, true);
        for &reference in &references {
            pending.extend(
                syntax
                    .type_references
                    .type_alias_applications(reference)
                    .map(|origin| origin.application),
            );
            syntax
                .type_references
                .retain_alias_header_reference(reference);
        }
    }
}

/// A structural callable signature's own `Name: Type` binder is either a proof
/// of a logical contract alias (`machine<Inner: NonzeroIsPositive>(n: u8)`) or
/// a runtime-capable finite value-family binder constrained by `requires`
/// (`machine<Width: u32>(...) requires Width == 16 || Width == 32`).
/// Any other value binder has no meaning on a callable type.
fn only_proof_binders(
    syntax: &SyntaxTrees,
    signature: &syntax_trees::item::StateSignature,
) -> Result<(), Diagnostic> {
    if signature.type_parameters.is_empty() {
        return Ok(());
    }
    let mut has_requires = None;
    for parameter in syntax.items.type_parameters(signature.type_parameters) {
        if matches!(parameter.kind, TypeParameterKind::Value { .. }) {
            let admitted = *has_requires.get_or_insert_with(|| {
                syntax
                    .items
                    .capability_contracts(signature.contracts)
                    .iter()
                    .any(|contract| {
                        contract.kind == syntax_trees::item::CapabilityContractKind::Requires
                    })
            });
            if !admitted {
                let name = parameter.name.as_str(syntax);
                return Err(Diagnostic::error(format!(
                    "a callable signature's own binder `{name}` must name a logical contract alias; write `const {name}: Type` for a static value",
                ))
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::CallableTypeInvalid));
            }
        }
    }
    Ok(())
}

impl Expansion<'_, '_> {
    fn parameters(
        &mut self,
        syntax: &mut SyntaxTrees,
        parameters: HandleSpan<syntax_trees::item::TypeParameter>,
        bound: &mut Vec<String>,
        callable_header: bool,
    ) -> Result<(), Diagnostic> {
        if parameters.is_empty() {
            return Ok(());
        }
        let parameter_span = parameters;
        let parameters = syntax.items.type_parameters(parameters).to_vec();
        bound.reserve(parameters.len());
        bound.extend(
            parameters
                .iter()
                .map(|parameter| parameter.name.as_str(syntax).to_owned()),
        );
        for (index, parameter) in parameters.into_iter().enumerate() {
            match parameter.kind {
                TypeParameterKind::Const { type_reference } => {
                    self.reference(syntax, type_reference, bound)?;
                    let contract = match syntax.type_references.type_reference(type_reference) {
                        TypeReferenceNode::Callable { signature } => {
                            let mut signature = syntax.items.state_signature(*signature).clone();
                            signature.name = parameter.name;
                            Some(syntax_trees::item::MachineParameterContract::Structural(
                                Box::new(signature),
                            ))
                        }
                        _ => super::callable_types::nominal_contract(
                            syntax,
                            self.selection,
                            type_reference,
                            bound,
                        )?,
                    };
                    if let Some(contract) = contract {
                        syntax.items.type_parameters_mut(parameter_span)[index].kind =
                            TypeParameterKind::Machine {
                                contract: Some(contract),
                            };
                    }
                }
                TypeParameterKind::Value { type_reference } => {
                    self.reference(syntax, type_reference, bound)?;
                    if callable_header
                        && let TypeReferenceNode::Callable { signature } =
                            syntax.type_references.type_reference(type_reference)
                    {
                        // A theorem asks for the alias's evidence, while `const`
                        // above asks for an executable selection. Retain the
                        // whole contract; its logical interpretation still owes
                        // checking and grants no operational authority.
                        let mut contract = syntax.items.state_signature(*signature).clone();
                        contract.name = parameter.name;
                        syntax.items.type_parameters_mut(parameter_span)[index].kind =
                            TypeParameterKind::Proof {
                                contract: Box::new(contract),
                            };
                    }
                }
                TypeParameterKind::Machine {
                    contract:
                        Some(syntax_trees::item::MachineParameterContract::Structural(signature)),
                }
                | TypeParameterKind::Proof {
                    contract: signature,
                } => {
                    self.signature(syntax, &signature, bound)?;
                    only_proof_binders(syntax, &signature)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn signature(
        &mut self,
        syntax: &mut SyntaxTrees,
        signature: &syntax_trees::item::StateSignature,
        bound: &mut Vec<String>,
    ) -> Result<(), Diagnostic> {
        let outer_mark = bound.len();
        let result = (|| {
            self.parameters(syntax, signature.type_parameters, bound, true)?;
            if !signature.parameters.is_empty() {
                let parameters = syntax.items.state_parameters(signature.parameters).to_vec();
                for parameter in parameters {
                    let reference = syntax.items.state_parameter(parameter).type_reference;
                    self.reference(syntax, reference, bound)?;
                    Self::retain_opening_names(syntax, reference, bound);
                }
            }
            self.reference(syntax, signature.return_type, bound)?;
            let has_contracts = !signature.contracts.is_empty();
            let has_body_statements = signature
                .default_body
                .is_some_and(|body| !body.statements.is_empty());
            if has_contracts || has_body_statements {
                let body_mark = bound.len();
                let body_result = (|| {
                    if !signature.parameters.is_empty() {
                        bound.extend(
                            syntax
                                .items
                                .state_parameters(signature.parameters)
                                .iter()
                                .map(|handle| {
                                    syntax
                                        .items
                                        .state_parameter(*handle)
                                        .name
                                        .as_str(syntax)
                                        .to_owned()
                                }),
                        );
                    }
                    if has_contracts {
                        Self::retain_contract_bindings(syntax, signature.contracts, bound);
                        self.contract_static_operands(syntax, signature.contracts, bound)?;
                    }
                    if let Some(body) = signature.default_body
                        && !body.statements.is_empty()
                    {
                        let statements = syntax.items.statements(body.statements).to_vec();
                        self.statements(syntax, &statements, bound)?;
                    }
                    Ok(())
                })();
                bound.truncate(body_mark);
                body_result?;
            }
            if let Some(body) = signature.default_body {
                self.nested_machines(syntax, body.nested_machines, bound)?;
            }
            Ok(())
        })();
        bound.truncate(outer_mark);
        result
    }

    fn statements(
        &mut self,
        syntax: &mut SyntaxTrees,
        statements: &[syntax_trees::statement::StatementHandle],
        bound: &mut Vec<String>,
    ) -> Result<(), Diagnostic> {
        if statements.is_empty() {
            return Ok(());
        }
        let mark = bound.len();
        let result = (|| {
            for statement in statements {
                if let syntax_trees::statement::StatementNode::Assembly(handle) =
                    syntax.statements.statement(*statement)
                {
                    let blocks = syntax
                        .statements
                        .assembly_blocks(syntax.statements.assembly(*handle).blocks)
                        .to_vec();
                    for block in blocks {
                        if !block.requires.is_empty() || !block.ranking.is_empty() {
                            let mut requires = syntax
                                .statements
                                .assembly_expressions(block.requires)
                                .to_vec();
                            requires.extend_from_slice(
                                syntax.statements.assembly_expressions(block.ranking),
                            );
                            for expression in requires {
                                self.expression_static_operands(syntax, expression, bound)?;
                            }
                        }
                        let instructions = if block.instructions.is_empty() {
                            Vec::new()
                        } else {
                            syntax
                                .statements
                                .assembly_instructions(block.instructions)
                                .to_vec()
                        };
                        self.statements(syntax, &instructions, bound)?;
                        if !block.ensures.is_empty() {
                            let ensures_mark = bound.len();
                            let ensures_result = (|| {
                                for instruction in instructions {
                                    Self::retain_statement_bindings(syntax, instruction, bound);
                                }
                                let ensures = syntax
                                    .statements
                                    .assembly_expressions(block.ensures)
                                    .to_vec();
                                for expression in ensures {
                                    self.expression_static_operands(syntax, expression, bound)?;
                                }
                                Ok(())
                            })();
                            bound.truncate(ensures_mark);
                            ensures_result?;
                        }
                    }
                    continue;
                }
                self.statement_static_operands(syntax, *statement, bound)?;
                for reference in super::generic_data::statement_type_inputs(syntax, *statement) {
                    self.reference(syntax, reference, bound)?;
                }
                Self::retain_statement_bindings(syntax, *statement, bound);
            }
            Ok(())
        })();
        bound.truncate(mark);
        result
    }

    fn machine(
        &mut self,
        syntax: &mut SyntaxTrees,
        machine: &syntax_trees::item::Machine,
        bound: &mut Vec<String>,
    ) -> Result<(), Diagnostic> {
        let outer_mark = bound.len();
        let result = (|| {
            self.parameters(syntax, machine.type_parameters, bound, true)?;
            Self::retain_contract_bindings(syntax, machine.contracts, bound);
            let states = if machine.states.is_empty() {
                Vec::new()
            } else {
                syntax.items.state_handles(machine.states).to_vec()
            };
            if !machine.contracts.is_empty() {
                let contract_mark = bound.len();
                if let Some(entry) = states.first() {
                    let entry_parameters = syntax.items.state(*entry).parameters;
                    if !entry_parameters.is_empty() {
                        bound.extend(syntax.items.state_parameters(entry_parameters).iter().map(
                            |handle| {
                                syntax
                                    .items
                                    .state_parameter(*handle)
                                    .name
                                    .as_str(syntax)
                                    .to_owned()
                            },
                        ));
                    }
                }
                let contract_result =
                    self.contract_static_operands(syntax, machine.contracts, bound);
                bound.truncate(contract_mark);
                contract_result?;
            }
            for handle in states {
                let state = syntax.items.state(handle).clone();
                let state_mark = bound.len();
                let state_result = (|| {
                    if !state.parameters.is_empty() {
                        let parameters = syntax.items.state_parameters(state.parameters).to_vec();
                        for parameter in parameters {
                            let reference = syntax.items.state_parameter(parameter).type_reference;
                            self.reference(syntax, reference, bound)?;
                            Self::retain_opening_names(syntax, reference, bound);
                        }
                    }
                    self.reference(syntax, state.return_type, bound)?;
                    if !state.contracts.is_empty() || !state.statements.is_empty() {
                        if !state.parameters.is_empty() {
                            bound.extend(
                                syntax.items.state_parameters(state.parameters).iter().map(
                                    |handle| {
                                        syntax
                                            .items
                                            .state_parameter(*handle)
                                            .name
                                            .as_str(syntax)
                                            .to_owned()
                                    },
                                ),
                            );
                        }
                        if !state.contracts.is_empty() {
                            Self::retain_contract_bindings(syntax, state.contracts, bound);
                            self.contract_static_operands(syntax, state.contracts, bound)?;
                        }
                        if !state.statements.is_empty() {
                            let statements = syntax.items.statements(state.statements).to_vec();
                            self.statements(syntax, &statements, bound)?;
                        }
                    }
                    Ok(())
                })();
                bound.truncate(state_mark);
                state_result?;
            }
            self.nested_machines(syntax, machine.nested_machines, bound)
        })();
        bound.truncate(outer_mark);
        result
    }

    fn nested_machines(
        &mut self,
        syntax: &mut SyntaxTrees,
        children: arena::HandleSpan<Item>,
        bound: &mut Vec<String>,
    ) -> Result<(), Diagnostic> {
        for child in children.handles() {
            let item = syntax.items.item(child).clone();
            self.item(syntax, child, &item, bound)?;
        }
        Ok(())
    }

    fn item(
        &mut self,
        syntax: &mut SyntaxTrees,
        handle: syntax_trees::item::ItemHandle,
        item: &Item,
        bound: &mut Vec<String>,
    ) -> Result<(), Diagnostic> {
        use syntax_trees::item::{ConformanceMember, DataMember};
        let mark = bound.len();
        let result = (|| {
            match item {
                Item::TypeAlias(alias) => {
                    self.parameters(syntax, alias.type_parameters, bound, false)?;
                    self.active.push(alias.name.source_span());
                    let result = self.reference(syntax, alias.expansion, bound);
                    self.active.pop();
                    result?;
                }
                Item::Domain(domain) => {
                    self.parameters(syntax, domain.type_parameters, bound, false)?;
                    // The carrier is a type use. The indices in the family header
                    // name its own binders, whose declared types were expanded above.
                    self.reference(syntax, domain.target_type, bound)?;
                }
                Item::Data(data) => {
                    self.parameters(syntax, data.type_parameters, bound, false)?;
                    for member_index in 0..data.members.count() as usize {
                        enum MemberTarget {
                            Field(TypeReferenceHandle),
                            VariantPayload(HandleSpan<syntax_trees::item::DataField>),
                            None,
                        }
                        let target = match &syntax.items.data_members(data.members)[member_index] {
                            DataMember::Field(field) => MemberTarget::Field(field.type_reference),
                            DataMember::Variant(variant) if !variant.payload.is_empty() => {
                                MemberTarget::VariantPayload(variant.payload)
                            }
                            DataMember::Variant(_) | DataMember::Retired(_) => MemberTarget::None,
                        };
                        match target {
                            MemberTarget::Field(reference) => {
                                self.reference(syntax, reference, bound)?;
                            }
                            MemberTarget::VariantPayload(payload) => {
                                for field_index in 0..payload.count() as usize {
                                    let reference = syntax.items.data_payload_fields(payload)
                                        [field_index]
                                        .type_reference;
                                    self.reference(syntax, reference, bound)?;
                                }
                            }
                            MemberTarget::None => {}
                        }
                    }
                }
                Item::Machine(machine) => self.machine(syntax, machine, bound)?,
                Item::Trait(definition) => {
                    self.parameters(syntax, definition.type_parameters, bound, false)?;
                    let mut added_trait_bounds = Vec::new();
                    if !definition.type_parameters.is_empty()
                        && syntax
                            .items
                            .type_parameters(definition.type_parameters)
                            .iter()
                            .any(|parameter| {
                                matches!(parameter.kind, TypeParameterKind::Const { .. })
                            })
                    {
                        for index in 0..definition.type_parameters.count() as usize {
                            let TypeParameterKind::Const { type_reference } =
                                syntax.items.type_parameters(definition.type_parameters)[index]
                                    .kind
                            else {
                                continue;
                            };
                            let trait_bound = match syntax
                                .type_references
                                .type_reference(type_reference)
                            {
                                TypeReferenceNode::Named(name) => {
                                    let head =
                                        name.as_str(syntax).split("::").next().unwrap_or_default();
                                    if !bound.iter().any(|b| b == head)
                                        && self.selection.type_declaration_kind(syntax, name)?
                                            == Some(SymbolKind::Trait)
                                    {
                                        Some(syntax_trees::item::GenericConformanceBound {
                                            binder: syntax
                                                .items
                                                .type_parameters(definition.type_parameters)[index]
                                                .name
                                                .clone(),
                                            trait_name: name.clone(),
                                            lifetime_arguments: Vec::new(),
                                            arguments: HandleSpan::empty(),
                                        })
                                    } else {
                                        None
                                    }
                                }
                                TypeReferenceNode::Generic {
                                    base_name,
                                    lifetime_arguments,
                                    arguments,
                                } => {
                                    let head = base_name
                                        .as_str(syntax)
                                        .split("::")
                                        .next()
                                        .unwrap_or_default();
                                    if !bound.iter().any(|b| b == head)
                                        && self
                                            .selection
                                            .type_declaration_kind(syntax, base_name)?
                                            == Some(SymbolKind::Trait)
                                    {
                                        Some(syntax_trees::item::GenericConformanceBound {
                                            binder: syntax
                                                .items
                                                .type_parameters(definition.type_parameters)[index]
                                                .name
                                                .clone(),
                                            trait_name: base_name.clone(),
                                            lifetime_arguments: lifetime_arguments.clone(),
                                            arguments: *arguments,
                                        })
                                    } else {
                                        None
                                    }
                                }
                                _ => None,
                            };
                            if let Some(trait_bound) = trait_bound {
                                syntax.items.type_parameters_mut(definition.type_parameters)
                                    [index]
                                    .kind = TypeParameterKind::Implementation;
                                added_trait_bounds.push(trait_bound);
                            }
                        }
                    }
                    if !added_trait_bounds.is_empty() {
                        let mut updated = definition.clone();
                        updated.conformance_bounds.extend(added_trait_bounds);
                        syntax.items.replace_item(handle, Item::Trait(updated));
                    }
                    if !definition.parents.is_empty() {
                        let parents = syntax
                            .type_references
                            .type_reference_handles(definition.parents)
                            .to_vec();
                        for parent in parents {
                            self.reference(syntax, parent, bound)?;
                        }
                    }
                    if let Some(reference) = definition.refines {
                        self.reference(syntax, reference, bound)?;
                    }
                    if !definition.machines.is_empty() {
                        let signatures =
                            syntax.items.state_signatures(definition.machines).to_vec();
                        for signature in signatures {
                            let signature = syntax.items.state_signature(signature).clone();
                            self.signature(syntax, &signature, bound)?;
                        }
                    }
                    for field_index in 0..definition.fields.count() as usize {
                        let reference = syntax.items.trait_fields(definition.fields)[field_index]
                            .type_reference;
                        self.reference(syntax, reference, bound)?;
                    }
                }
                Item::Conformance(definition) => {
                    self.parameters(syntax, definition.type_parameters, bound, false)?;
                    if !definition.trait_arguments.is_empty() {
                        let arguments = syntax
                            .type_references
                            .type_reference_handles(definition.trait_arguments)
                            .to_vec();
                        for argument in arguments {
                            self.reference(syntax, argument, bound)?;
                        }
                    }
                    if !definition.members.is_empty() {
                        let members = syntax
                            .items
                            .conformance_members(definition.members)
                            .to_vec();
                        for member in members {
                            let (ConformanceMember::Machine(machine)
                            | ConformanceMember::Synthesized(machine)
                            | ConformanceMember::TraitDefault { machine, .. }) = member
                            else {
                                // A selection row names an existing machine and has no body.
                                continue;
                            };
                            self.machine(syntax, &machine, bound)?;
                        }
                    }
                }
                Item::Const(definition) => {
                    if definition.type_reference.is_valid() {
                        self.reference(syntax, definition.type_reference, bound)?;
                    }
                    self.expression_static_operands(syntax, definition.value(), bound)?;
                }
                _ => {}
            }
            Ok(())
        })();
        bound.truncate(mark);
        result
    }
}

#[cfg(test)]
mod type_alias_tests;
