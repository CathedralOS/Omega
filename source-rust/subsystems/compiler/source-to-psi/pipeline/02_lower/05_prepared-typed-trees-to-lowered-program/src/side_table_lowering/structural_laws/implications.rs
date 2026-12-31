// Named implications are transparent definitions. Preserve the written result
// separately from the body so Stage 06 must check the latter against the former.
use super::*;
use mathematical_kernel::{GenericPlainData, GenericPlainField, PlainData, PlainField};
use symbol_resolved_trees::side_table::{IntrinsicDeclaration, SymbolId};
use syntax_trees::item::{
    MathematicalDefinitionBody, MathematicalParameterHandle, MathematicalTypeHandle,
    MathematicalTypeNode,
};
use syntax_trees::types::TypeReferenceNode;
use terminal_check_tables::mathematics::{ArgumentBinder, ArgumentSite};
mod inductives;
pub(super) mod parameters;
mod quotients;
mod records;
use inductives::GenericFamily;
use parameters::{Definition, Parameter};
use records::DependentRecord;

#[derive(Clone, Copy, PartialEq, Eq)]
enum FoundationWrapper {
    Squash,
    Box,
}

fn foundation_wrapper(
    context: &SideTableContext<'_>,
    path: &[syntax_trees::identifier::Identifier],
) -> Option<FoundationWrapper> {
    if super::super::access::library_member(
        context,
        path,
        &["language", "core", "proof", "foundation"],
        "Squash",
    ) {
        Some(FoundationWrapper::Squash)
    } else if super::super::access::library_member(
        context,
        path,
        &["language", "core", "proof", "foundation"],
        "Box",
    ) {
        Some(FoundationWrapper::Box)
    } else {
        None
    }
}

fn is_proof_foundation_operation(intrinsic: IntrinsicDeclaration) -> bool {
    matches!(
        intrinsic,
        IntrinsicDeclaration::ProofAbsurd
            | IntrinsicDeclaration::ProofBoxIntro
            | IntrinsicDeclaration::ProofUnbox
            | IntrinsicDeclaration::ProofOpenBox
            | IntrinsicDeclaration::ProofSquashIntro
            | IntrinsicDeclaration::ProofOpenSquash
            | IntrinsicDeclaration::ProofReflexivity
            | IntrinsicDeclaration::ProofEliminateIdentity
            | IntrinsicDeclaration::ProofMaximumLevel
    )
}

fn is_admitted_definition(
    definitions: &[(SymbolId, Option<Definition>)],
    symbol: SymbolId,
) -> bool {
    definitions
        .binary_search_by_key(&symbol, |row| row.0)
        .ok()
        .is_some_and(|position| definitions[position].1.is_some())
}

fn data_uses_proof_foundation(context: &SideTableContext<'_>, symbol: SymbolId) -> bool {
    let Some(item_handle) = context.item_for_symbol(symbol.raw()) else {
        return false;
    };
    let Item::Data(data) = context.syntax.items.item(item_handle) else {
        return false;
    };
    if data.supply_mode != language_core::DataSupplyMode::CheckedShape
        || data.generic_instance.is_some()
        || data.quotient.is_some()
        || data.access_policy.is_some()
        || !data.lifetime_parameters.is_empty()
        || data.properties != syntax_trees::item::DataProperties::default()
    {
        return false;
    }
    let members = context.syntax.items.data_members(data.members);
    if members.is_empty()
        || members
            .iter()
            .any(|member| !matches!(member, syntax_trees::item::DataMember::Field(_)))
    {
        return false;
    }
    // Exclude records carrying callable type aliases (e.g. `cauchy::Samples` with
    // `at: Sampler<State>`) or primitive runtime scalars.
    let all_fields_kernel_compatible = members.iter().all(|member| {
        let syntax_trees::item::DataMember::Field(field) = member else {
            return false;
        };
        if field.mathematical_type.is_some() {
            return true;
        }
        if !field.type_reference.is_valid() {
            return false;
        }
        if let Some(field_sym) = context
            .resolved
            .type_symbol(context.dense_index, field.type_reference)
            && let Some(field_item) = context.item_for_symbol(field_sym.raw())
            && matches!(
                context.syntax.items.item(field_item),
                Item::TypeAlias(_) | Item::Machine(_) | Item::Domain(_)
            )
        {
            return false;
        }
        true
    });
    if !all_fields_kernel_compatible {
        return false;
    }
    let type_parameters = context.syntax.items.type_parameters(data.type_parameters);
    if parameters::has_sort_or_level_parameter(context, type_parameters) {
        return true;
    }
    members.iter().any(|member| match member {
        syntax_trees::item::DataMember::Field(field) => {
            field.mathematical_type.is_some()
                || (field.type_reference.is_valid()
                    && context
                        .resolved
                        .type_symbol(context.dense_index, field.type_reference)
                        .and_then(|sym| context.resolved.intrinsic(sym.raw()))
                        .is_some_and(|intrinsic| {
                            matches!(
                                intrinsic,
                                IntrinsicDeclaration::UniverseLevel
                                    | IntrinsicDeclaration::TypeWitness
                                    | IntrinsicDeclaration::Strict
                                    | IntrinsicDeclaration::Identity
                                    | IntrinsicDeclaration::ProofEmpty
                            )
                        }))
        }
        _ => false,
    })
}

fn type_reference_uses_proof_foundation(
    context: &SideTableContext<'_>,
    definitions: &[(SymbolId, Option<Definition>)],
    reference: TypeReferenceHandle,
) -> bool {
    if !reference.is_valid() {
        return false;
    }
    if let Some(symbol) = context.resolved.type_symbol(context.dense_index, reference)
        && (is_admitted_definition(definitions, symbol)
            || data_uses_proof_foundation(context, symbol)
            || quotients::is_quotient_data(context, symbol)
            || matches!(
                context.resolved.intrinsic(symbol.raw()),
                Some(IntrinsicDeclaration::Identity | IntrinsicDeclaration::ProofEmpty)
            ))
    {
        return true;
    }
    let references = &context.syntax.type_references;
    match references.type_reference(reference) {
        TypeReferenceNode::ConstExpression(expression) => {
            expression_uses_proof_foundation(context, definitions, *expression)
        }
        TypeReferenceNode::Generic { arguments, .. } => references
            .type_reference_handles(*arguments)
            .iter()
            .any(|&arg| type_reference_uses_proof_foundation(context, definitions, arg)),
        TypeReferenceNode::StaticSelection(selection) => {
            foundation_wrapper(context, &selection.path).is_some()
                || selection.application.as_ref().is_some_and(|application| {
                    application.arguments.iter().any(|arg| {
                        arg.type_reference.is_valid()
                            && type_reference_uses_proof_foundation(
                                context,
                                definitions,
                                arg.type_reference,
                            )
                    })
                })
        }
        _ => false,
    }
}

fn mathematical_type_uses_proof_foundation(
    context: &SideTableContext<'_>,
    definitions: &[(SymbolId, Option<Definition>)],
    handle: MathematicalTypeHandle,
) -> bool {
    match context.syntax.items.mathematical_type(handle) {
        MathematicalTypeNode::Ordinary(reference) => {
            type_reference_uses_proof_foundation(context, definitions, *reference)
        }
        MathematicalTypeNode::Arrow {
            domain, codomain, ..
        } => {
            mathematical_type_uses_proof_foundation(context, definitions, *domain)
                || mathematical_type_uses_proof_foundation(context, definitions, *codomain)
        }
        MathematicalTypeNode::Application { callee, arguments } => {
            mathematical_type_uses_proof_foundation(context, definitions, *callee)
                || context
                    .syntax
                    .expressions
                    .expression_handles(*arguments)
                    .iter()
                    .any(|&arg| expression_uses_proof_foundation(context, definitions, arg))
        }
    }
}

fn expression_uses_proof_foundation(
    context: &SideTableContext<'_>,
    definitions: &[(SymbolId, Option<Definition>)],
    expression: ExpressionHandle,
) -> bool {
    if quotients::expression_mentions_quotient_evidence(context, expression) {
        return true;
    }
    let expressions = &context.syntax.expressions;
    match expressions.expression(expression) {
        ExpressionNode::Name { application, .. } => {
            let symbol_uses = context
                .resolved
                .expression_symbol(context.dense_index, expression)
                .is_some_and(|symbol| {
                    is_admitted_definition(definitions, symbol)
                        || context
                            .resolved
                            .intrinsic(symbol.raw())
                            .is_some_and(|intrinsic| {
                                intrinsic == IntrinsicDeclaration::ProofEmpty
                                    || is_proof_foundation_operation(intrinsic)
                            })
                });
            let static_args_use = application.as_ref().is_some_and(|app| {
                app.arguments.iter().any(|arg| {
                    arg.type_reference.is_valid()
                        && type_reference_uses_proof_foundation(
                            context,
                            definitions,
                            arg.type_reference,
                        )
                })
            });
            symbol_uses || static_args_use
        }
        ExpressionNode::Call(call) => {
            let callee_uses = call.callee.is_valid()
                && context
                    .resolved
                    .expression_symbol(context.dense_index, call.callee)
                    .is_some_and(|symbol| {
                        is_admitted_definition(definitions, symbol)
                            || context
                                .resolved
                                .intrinsic(symbol.raw())
                                .is_some_and(is_proof_foundation_operation)
                    });
            let static_args_use = call.machine_arguments.iter().any(|arg| {
                arg.type_reference.is_valid()
                    && type_reference_uses_proof_foundation(
                        context,
                        definitions,
                        arg.type_reference,
                    )
            });
            callee_uses
                || static_args_use
                || (call.callee.is_valid()
                    && expression_uses_proof_foundation(context, definitions, call.callee))
                || expressions
                    .expression_handles(call.arguments)
                    .iter()
                    .any(|&arg| expression_uses_proof_foundation(context, definitions, arg))
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = expressions.cast(*cast_handle);
            expression_uses_proof_foundation(context, definitions, cast.value)
                || (cast.target_type.is_valid()
                    && type_reference_uses_proof_foundation(context, definitions, cast.target_type))
        }
        ExpressionNode::Binary(binary) => {
            expression_uses_proof_foundation(context, definitions, binary.left)
                || expression_uses_proof_foundation(context, definitions, binary.right)
        }
        ExpressionNode::StructLiteral(literal_handle) => expressions
            .struct_fields(expressions.struct_literal(*literal_handle).fields)
            .iter()
            .any(|field| expression_uses_proof_foundation(context, definitions, field.value)),
        ExpressionNode::Match(matched) => expressions
            .match_arms(matched.arms)
            .iter()
            .any(|arm| expression_uses_proof_foundation(context, definitions, arm.value)),
        _ => false,
    }
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum BinderKind<'syntax> {
    Parameter,
    Field {
        capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
        pattern_head: ExpressionHandle,
        field_index: u32,
        field_name: &'syntax str,
    },
    RecursiveResult {
        definition: SymbolId,
        subject: usize,
        field: usize,
        parameters: usize,
        strict: bool,
        reverted: Vec<usize>,
    },
}

#[derive(Clone)]
pub(super) struct Binder<'syntax> {
    pub(super) symbol: Option<SymbolId>,
    pub(super) pattern_name: Option<&'syntax str>,
    pub(super) ty: TermHandle,
    pub(super) kind: BinderKind<'syntax>,
}

pub(in crate::side_table_lowering) fn append(
    context: &SideTableContext<'_>,
    signature: &mut MathematicalSignature,
    entry: MachineId,
    collect_mathematics: bool,
) -> Checked<()> {
    let syntax = context.syntax;
    // Only earlier kernel declarations become available for applications.
    // Keep parser order for emission and a sorted index for symbol lookups.
    let mut definitions: Vec<_> = context
        .resolved
        .mathematical_definitions
        .iter()
        .map(|&(symbol, _)| (symbol, None))
        .collect();
    definitions.sort_unstable_by_key(|row| row.0);
    let mut layouts = Vec::new();
    let mut levels = Vec::new();
    let mut sort_binders = Vec::new();
    let mut generics: Vec<GenericFamily<'_>> = Vec::new();
    let mut records: Vec<DependentRecord<'_>> = Vec::new();
    // Order source files topologically by import edges (dependencies before
    // importers) while preserving exact declaration order within each file.
    let mut source_order: Vec<source_text::SourceId> = Vec::new();
    for &(_, handle) in &context.resolved.mathematical_definitions {
        let source_id = syntax
            .root_mathematical_definition(handle)
            .name
            .source_span()
            .source_id;
        if !source_order.contains(&source_id) {
            source_order.push(source_id);
        }
    }
    let mut sorted_sources: Vec<source_text::SourceId> = Vec::with_capacity(source_order.len());
    let mut visited_sources: Vec<source_text::SourceId> = Vec::with_capacity(source_order.len());
    fn visit_source(
        source: source_text::SourceId,
        aliases: &[(source_text::SourceId, Box<str>, source_text::SourceId)],
        present: &[source_text::SourceId],
        visited: &mut Vec<source_text::SourceId>,
        sorted: &mut Vec<source_text::SourceId>,
    ) {
        if visited.contains(&source) {
            return;
        }
        visited.push(source);
        for &(importer, _, target) in aliases {
            if importer == source {
                visit_source(target, aliases, present, visited, sorted);
            }
        }
        if present.contains(&source) {
            sorted.push(source);
        }
    }
    for &source_id in &source_order {
        visit_source(
            source_id,
            &context.resolved.file_alias_spellings,
            &source_order,
            &mut visited_sources,
            &mut sorted_sources,
        );
    }
    let ordered_definitions: Vec<_> = sorted_sources
        .iter()
        .flat_map(|&source_id| {
            context
                .resolved
                .mathematical_definitions
                .iter()
                .copied()
                .filter(move |&(_, handle)| {
                    syntax
                        .root_mathematical_definition(handle)
                        .name
                        .source_span()
                        .source_id
                        == source_id
                })
        })
        .collect();
    for (symbol, handle) in ordered_definitions {
        if definitions
            .binary_search_by_key(&symbol, |row| row.0)
            .ok()
            .is_some_and(|position| definitions[position].1.is_some())
        {
            continue;
        }
        let definition = syntax.root_mathematical_definition(handle);
        let parameters = syntax.items.mathematical_parameters(definition.parameters);
        // A proposition can itself be a generic parameter. Its witnesses
        // then have a named domain, not a literal Strict domain.
        let generics_params = syntax.items.type_parameters(definition.type_parameters);
        let is_pure_nullary_strict = parameters.is_empty()
            && matches!(
                syntax.items.mathematical_type(definition.result),
                MathematicalTypeNode::Ordinary(reference)
                    if context.resolved.is_strict_type(context.dense_index, *reference)
            )
            && match definition.body {
                MathematicalDefinitionBody::DependentArrow { .. } => true,
                MathematicalDefinitionBody::Definition(body) => {
                    match syntax.expressions.expression(body) {
                        ExpressionNode::Name { members, .. } => {
                            let path = syntax.expressions.identifier_path_members(*members);
                            foundation_wrapper(context, path).is_some()
                                || context
                                    .resolved
                                    .expression_symbol(context.dense_index, body)
                                    .is_some_and(|sym| {
                                        matches!(
                                            context.resolved.intrinsic(sym.raw()),
                                            Some(
                                                IntrinsicDeclaration::Identity
                                                    | IntrinsicDeclaration::ProofEmpty
                                            )
                                        ) || context.item_for_symbol(sym.raw()).is_some_and(
                                            |item| matches!(syntax.items.item(item), Item::Data(_)),
                                        )
                                    })
                        }
                        ExpressionNode::Call(call) => {
                            let callee = call.callee;
                            callee.is_valid()
                                && context
                                    .resolved
                                    .expression_symbol(context.dense_index, callee)
                                    .and_then(|sym| context.resolved.intrinsic(sym.raw()))
                                    .is_some_and(|intrinsic| {
                                        intrinsic == IntrinsicDeclaration::Identity
                                            || is_proof_foundation_operation(intrinsic)
                                    })
                        }
                        _ => false,
                    }
                }
                MathematicalDefinitionBody::Assumption => false,
            };
        let uses_proof_foundation_body = match definition.body {
            MathematicalDefinitionBody::Definition(body) => {
                expression_uses_proof_foundation(context, &definitions, body)
            }
            MathematicalDefinitionBody::DependentArrow { body, .. } => {
                expression_uses_proof_foundation(context, &definitions, body)
            }
            MathematicalDefinitionBody::Assumption => false,
        };
        let uses_proof_foundation_types =
            mathematical_type_uses_proof_foundation(context, &definitions, definition.result)
                || parameters.iter().any(|&parameter| {
                    mathematical_type_uses_proof_foundation(
                        context,
                        &definitions,
                        syntax.items.mathematical_parameter(parameter).ty,
                    )
                });
        if !parameters::has_sort_or_level_parameter(context, generics_params)
            && !is_pure_nullary_strict
            && !uses_proof_foundation_body
            && !uses_proof_foundation_types
            && !parameters.iter().any(|&parameter| {
                let domain = syntax.items.mathematical_parameter(parameter).ty;
                matches!(syntax.items.mathematical_type(domain),
                    MathematicalTypeNode::Ordinary(reference)
                        if context.resolved.is_strict_type(context.dense_index, *reference)
                            || context
                                .resolved
                                .type_symbol(context.dense_index, *reference)
                                .and_then(|sym| context.resolved.intrinsic(sym.raw()))
                                == Some(IntrinsicDeclaration::ProofEmpty))
            })
        {
            continue;
        }
        let body_and_inner = match definition.body {
            MathematicalDefinitionBody::Definition(body) => Some((body, &[][..])),
            MathematicalDefinitionBody::DependentArrow { binders, body } => {
                Some((body, syntax.items.mathematical_parameters(binders)))
            }
            MathematicalDefinitionBody::Assumption => None,
        };
        if !collect_mathematics {
            return Err(
                Unserved::Type("a named implication requires the mathematical signature")
                    .at_machine(entry),
            );
        }
        let inner_len = body_and_inner.map_or(0, |(_, inner)| inner.len());
        let mut binders = Vec::with_capacity(parameters.len() + inner_len);
        levels.clear();
        sort_binders.clear();
        let sites_start = signature.argument_sources.sites.len();
        let (layout, level_arity, mut result, mut proof, domains) = {
            let mut reader = Reader {
                entry,
                current_definition: symbol,
                current_layout: 0..0,
                context,
                definitions: &mut definitions,
                levels: &mut levels,
                sort_binders: &mut sort_binders,
                layouts: &mut layouts,
                generics: &mut generics,
                records: &mut records,
                signature,
                scope: None,
            };
            let mut domains = Vec::new();
            let layout = reader
                .parameters(&mut binders, &mut domains, generics_params)
                .ok_or_else(|| {
                    Unserved::Type("named implication static parameters").at_machine(entry)
                })?;
            reader.current_layout = layout.clone();
            let level_arity = u32::try_from(reader.levels.len())
                .map_err(|_| Unserved::Type("named implication level arity").at_machine(entry))?;
            domains.extend(reader.domains(&mut binders, parameters).ok_or_else(|| {
                Unserved::Type("named implication parameter domain").at_machine(entry)
            })?);
            let result = reader
                .ty(&mut binders, definition.result)
                .ok_or_else(|| Unserved::Type("named implication result").at_machine(entry))?;
            let proof = if let Some((body, inner)) = body_and_inner {
                let inner_domains = reader.domains(&mut binders, inner).ok_or_else(|| {
                    Unserved::Type("named implication arrow domain").at_machine(entry)
                })?;
                let recursive_definition = inner.is_empty().then_some(symbol);
                let expected_body = inner.is_empty().then_some(result);
                let mut proof = reader.term(&binders, body, expected_body, recursive_definition)?;
                for domain in inner_domains.into_iter().rev() {
                    proof = reader.signature.arena.insert(Term::Pi {
                        domain,
                        codomain: proof,
                    });
                }
                Some(proof)
            } else {
                None
            };
            (layout, level_arity, result, proof, domains)
        };
        for domain in domains.into_iter().rev() {
            result = signature.arena.insert(Term::Pi {
                domain,
                codomain: result,
            });
            if let Some(body_term) = proof {
                proof = Some(signature.arena.insert(Term::Lambda {
                    domain,
                    body: body_term,
                }));
            }
        }
        let declaration_position = signature.declarations.len();
        for site in &mut signature.argument_sources.sites[sites_start..] {
            site.declaration = declaration_position;
        }
        let index = u32::try_from(declaration_position)
            .map_err(|_| Unserved::Type("named implication declaration index").at_machine(entry))?;
        let position = definitions
            .binary_search_by_key(&symbol, |row| row.0)
            .map_err(|_| Unserved::Type("named implication symbol").at_machine(entry))?;
        definitions[position].1 = Some(Definition { index, layout });
        match proof {
            Some(proof_term) => {
                signature.declarations.push(Declaration::definition(
                    level_arity,
                    result,
                    proof_term,
                ));
                signature.entries.push(SignatureEntry {
                    name: definition.name.as_str(syntax).into(),
                    kind: SignatureEntryKind::Function {
                        machine: SymbolHandle::from_parts(symbol.raw(), 1),
                        cases: None,
                    },
                });
            }
            None => {
                signature
                    .declarations
                    .push(Declaration::assumption(level_arity, result));
                signature.entries.push(SignatureEntry {
                    name: definition.name.as_str(syntax).into(),
                    kind: SignatureEntryKind::Assumption {
                        declaration: SymbolHandle::from_parts(symbol.raw(), 1),
                    },
                });
            }
        }
    }
    Ok(())
}

struct Reader<'scope, 'syntax> {
    entry: MachineId,
    current_definition: SymbolId,
    current_layout: std::ops::Range<usize>,
    definitions: &'scope mut [(SymbolId, Option<Definition>)],
    layouts: &'scope mut Vec<Parameter>,
    levels: &'scope mut Vec<SymbolId>,
    sort_binders: &'scope mut Vec<(SymbolId, Level)>,
    generics: &'scope mut Vec<GenericFamily<'syntax>>,
    records: &'scope mut Vec<DependentRecord<'syntax>>,
    context: &'scope SideTableContext<'syntax>,
    signature: &'scope mut MathematicalSignature,
    scope: Option<usize>,
}

impl<'syntax> Reader<'_, 'syntax> {
    pub(super) fn ensure_definition(&mut self, symbol: SymbolId) -> Option<usize> {
        let position = self
            .definitions
            .binary_search_by_key(&symbol, |row| row.0)
            .ok()?;
        if self.definitions[position].1.is_some() {
            return Some(position);
        }
        if symbol == self.current_definition {
            return None;
        }
        let (_, handle) = self
            .context
            .resolved
            .mathematical_definitions
            .iter()
            .copied()
            .find(|&(def_sym, _)| def_sym == symbol)?;
        let syntax = self.context.syntax;
        let definition = syntax.root_mathematical_definition(handle);
        let body_and_inner = match definition.body {
            MathematicalDefinitionBody::Definition(body) => Some((body, &[][..])),
            MathematicalDefinitionBody::DependentArrow { binders, body } => {
                Some((body, syntax.items.mathematical_parameters(binders)))
            }
            MathematicalDefinitionBody::Assumption => None,
        };
        let parameters = syntax.items.mathematical_parameters(definition.parameters);
        let generics_params = syntax.items.type_parameters(definition.type_parameters);

        let saved_definition = self.current_definition;
        let saved_layout = self.current_layout.clone();
        let saved_levels = std::mem::take(self.levels);
        let saved_sort_binders = std::mem::take(self.sort_binders);
        let saved_scope = self.scope.take();
        let saved_layouts_len = self.layouts.len();
        let saved_decls_len = self.signature.declarations.len();
        let saved_entries_len = self.signature.entries.len();
        let saved_sites_len = self.signature.argument_sources.sites.len();

        self.current_definition = symbol;
        let lowered =
            (|| -> Option<(std::ops::Range<usize>, u32, TermHandle, Option<TermHandle>)> {
                let inner_len = body_and_inner.map_or(0, |(_, inner)| inner.len());
                let mut def_binders = Vec::with_capacity(parameters.len() + inner_len);
                let mut domains = Vec::new();
                let layout = self.parameters(&mut def_binders, &mut domains, generics_params)?;
                self.current_layout = layout.clone();
                let level_arity = u32::try_from(self.levels.len()).ok()?;
                domains.extend(self.domains(&mut def_binders, parameters)?);
                let mut result = self.ty(&mut def_binders, definition.result)?;
                let mut proof = if let Some((body, inner)) = body_and_inner {
                    let inner_domains = self.domains(&mut def_binders, inner)?;
                    let recursive_definition = inner.is_empty().then_some(symbol);
                    let expected_body = inner.is_empty().then_some(result);
                    let mut proof = self
                        .term(&def_binders, body, expected_body, recursive_definition)
                        .ok()?;
                    for domain in inner_domains.into_iter().rev() {
                        proof = self.signature.arena.insert(Term::Pi {
                            domain,
                            codomain: proof,
                        });
                    }
                    Some(proof)
                } else {
                    None
                };
                for domain in domains.into_iter().rev() {
                    result = self.signature.arena.insert(Term::Pi {
                        domain,
                        codomain: result,
                    });
                    if let Some(body_term) = proof {
                        proof = Some(self.signature.arena.insert(Term::Lambda {
                            domain,
                            body: body_term,
                        }));
                    }
                }
                Some((layout, level_arity, result, proof))
            })();

        self.current_definition = saved_definition;
        self.current_layout = saved_layout;
        *self.levels = saved_levels;
        *self.sort_binders = saved_sort_binders;
        self.scope = saved_scope;

        let Some((layout, level_arity, result, proof)) = lowered else {
            self.layouts.truncate(saved_layouts_len);
            self.signature.declarations.truncate(saved_decls_len);
            self.signature.entries.truncate(saved_entries_len);
            self.signature
                .argument_sources
                .sites
                .truncate(saved_sites_len);
            return None;
        };

        let declaration_position = self.signature.declarations.len();
        for site in &mut self.signature.argument_sources.sites[saved_sites_len..] {
            site.declaration = declaration_position;
        }
        let index = u32::try_from(declaration_position).ok()?;
        self.definitions[position].1 = Some(Definition { index, layout });
        match proof {
            Some(proof_term) => {
                self.signature.declarations.push(Declaration::definition(
                    level_arity,
                    result,
                    proof_term,
                ));
                self.signature.entries.push(SignatureEntry {
                    name: definition.name.as_str(syntax).into(),
                    kind: SignatureEntryKind::Function {
                        machine: SymbolHandle::from_parts(symbol.raw(), 1),
                        cases: None,
                    },
                });
            }
            None => {
                self.signature
                    .declarations
                    .push(Declaration::assumption(level_arity, result));
                self.signature.entries.push(SignatureEntry {
                    name: definition.name.as_str(syntax).into(),
                    kind: SignatureEntryKind::Assumption {
                        declaration: SymbolHandle::from_parts(symbol.raw(), 1),
                    },
                });
            }
        }
        Some(position)
    }

    pub(super) fn bind_name(&mut self, domain: TermHandle, name: Option<&str>) {
        let parent = self.scope;
        self.scope = Some(self.signature.argument_sources.binders.len());
        self.signature
            .argument_sources
            .binders
            .push(ArgumentBinder {
                domain,
                parent,
                name: name.map(Into::into),
            });
    }

    fn needs_expected_argument_type(&self, input: ExpressionHandle) -> bool {
        let expressions = &self.context.syntax.expressions;
        match expressions.expression(input) {
            ExpressionNode::Match(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::Call(_) => true,
            ExpressionNode::Name {
                application: None, ..
            } => self
                .context
                .resolved
                .expression_symbol(self.context.dense_index, input)
                .and_then(|symbol| self.context.resolved.variant_owner(symbol))
                .is_some(),
            _ => false,
        }
    }

    pub(super) fn whnf_in_context(
        &mut self,
        binders: &[Binder<'syntax>],
        term: TermHandle,
    ) -> Option<TermHandle> {
        let context = self.kernel_context(binders)?;
        mathematical_kernel::weak_head_normalize(
            &mut self.signature.arena,
            context.signature(),
            term,
            &mut Default::default(),
        )
        .ok()
    }

    fn infer_type_in_context(
        &mut self,
        binders: &[Binder<'syntax>],
        term: TermHandle,
    ) -> Option<TermHandle> {
        let context = self.kernel_context(binders)?;
        mathematical_kernel::infer_type(
            &mut self.signature.arena,
            &context,
            term,
            &mut Default::default(),
        )
        .ok()
    }

    fn infer_whnf_type_in_context(
        &mut self,
        binders: &[Binder<'syntax>],
        term: TermHandle,
    ) -> Option<TermHandle> {
        let context = self.kernel_context(binders)?;
        let mut budget = Default::default();
        let inferred =
            mathematical_kernel::infer_type(&mut self.signature.arena, &context, term, &mut budget)
                .ok()?;
        mathematical_kernel::weak_head_normalize(
            &mut self.signature.arena,
            context.signature(),
            inferred,
            &mut budget,
        )
        .ok()
    }

    fn expected_application_domain(
        &mut self,
        binders: &[Binder<'syntax>],
        function: TermHandle,
    ) -> Option<TermHandle> {
        let context = self.kernel_context(binders)?;
        let mut budget = Default::default();
        let inferred = mathematical_kernel::infer_type(
            &mut self.signature.arena,
            &context,
            function,
            &mut budget,
        )
        .ok()?;
        let normalized = mathematical_kernel::weak_head_normalize(
            &mut self.signature.arena,
            context.signature(),
            inferred,
            &mut budget,
        )
        .ok()?;
        match self.signature.arena.get(normalized) {
            Term::Pi { domain, .. } => Some(domain),
            _ => None,
        }
    }

    fn apply(
        &mut self,
        binders: &[Binder<'syntax>],
        mut function: TermHandle,
        inputs: &[ExpressionHandle],
    ) -> Checked<TermHandle> {
        for (index, &input) in inputs.iter().enumerate() {
            let expected = self
                .needs_expected_argument_type(input)
                .then(|| self.expected_application_domain(binders, function))
                .flatten();
            let argument = self.term(binders, input, expected, None)?;
            function = self
                .signature
                .arena
                .insert(Term::Apply { function, argument });
            self.signature.argument_sources.sites.push(ArgumentSite {
                declaration: 0,
                application: function,
                position: index + 1,
                span: self.context.syntax.expressions.source_span(input),
                scope: self.scope,
            });
        }
        Ok(function)
    }

    fn kernel_context(&self, binders: &[Binder<'syntax>]) -> Option<mathematical_kernel::Context> {
        let level_arity = u32::try_from(self.levels.len()).ok()?;
        let signature =
            mathematical_kernel::Signature::from_declarations(self.signature.declarations.clone());
        let mut context =
            mathematical_kernel::Context::with_level_arity(level_arity).with_signature(signature);
        for binder in binders {
            context = context.extend(binder.ty);
        }
        Some(context)
    }

    fn domains(
        &mut self,
        binders: &mut Vec<Binder<'syntax>>,
        parameters: &[MathematicalParameterHandle],
    ) -> Option<Vec<TermHandle>> {
        let mut domains = Vec::with_capacity(parameters.len());
        for &handle in parameters {
            let parameter = self.context.syntax.items.mathematical_parameter(handle);
            let domain = self.ty(binders, parameter.ty)?;
            let binder = self
                .context
                .resolved
                .parameter_symbol(parameter.name.source_span())?;
            binders.push(Binder {
                symbol: Some(binder),
                pattern_name: Some(parameter.name.as_str(self.context.syntax)),
                ty: domain,
                kind: BinderKind::Parameter,
            });
            self.bind_name(domain, Some(parameter.name.as_str(self.context.syntax)));
            domains.push(domain);
        }
        Some(domains)
    }

    fn variable_with_name(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
        name: Option<&str>,
    ) -> Option<TermHandle> {
        if let Some(distance) = binders.iter().rev().position(|binder| {
            binder.kind == BinderKind::Parameter && binder.symbol == Some(symbol)
        }) {
            return Some(
                self.signature
                    .arena
                    .insert(Term::Variable(u32::try_from(distance).ok()?)),
            );
        }
        if let Some(spelling) = name
            && let Some(distance) = binders.iter().rev().position(|binder| {
                matches!(
                    binder.kind,
                    BinderKind::Parameter | BinderKind::Field { .. }
                ) && binder.pattern_name == Some(spelling)
            })
        {
            return Some(
                self.signature
                    .arena
                    .insert(Term::Variable(u32::try_from(distance).ok()?)),
            );
        }
        self.instantiate(binders, symbol, &[])
    }

    fn variable(&mut self, binders: &[Binder<'syntax>], symbol: SymbolId) -> Option<TermHandle> {
        self.variable_with_name(binders, symbol, None)
    }

    fn level(&self, reference: TypeReferenceHandle) -> Option<Level> {
        let syntax = self.context.syntax;
        let references = &syntax.type_references;
        let argument = match references.type_reference(reference) {
            TypeReferenceNode::Generic {
                arguments,
                lifetime_arguments,
                ..
            } if lifetime_arguments.is_empty() => {
                let [argument] = references.type_reference_handles(*arguments) else {
                    return None;
                };
                *argument
            }
            TypeReferenceNode::StaticSelection(selection) => {
                let application = selection.application.as_ref()?;
                if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
                    return None;
                }
                let [argument] = application.arguments.as_ref() else {
                    return None;
                };
                return self.static_level(argument);
            }
            _ => return None,
        };
        if !argument.is_valid() {
            return None;
        }
        self.reference_level(argument)
    }

    pub(super) fn sort(
        &self,
        reference: TypeReferenceHandle,
        intrinsic: IntrinsicDeclaration,
    ) -> Option<Sort> {
        match intrinsic {
            IntrinsicDeclaration::Strict => Some(Sort::Strict(self.level(reference)?)),
            IntrinsicDeclaration::TypeWitness => Some(Sort::Type(self.level(reference)?)),
            _ => None,
        }
    }

    pub(super) fn named_type_or_variable(
        &mut self,
        binders: &[Binder<'syntax>],
        symbol: SymbolId,
    ) -> Option<TermHandle> {
        if let Some(term) = self.variable(binders, symbol) {
            return Some(term);
        }
        if self.context.resolved.intrinsic(symbol.raw()) == Some(IntrinsicDeclaration::ProofEmpty) {
            return Some(self.signature.arena.insert(Term::Empty));
        }
        self.named_data_type(binders, symbol, &[])
            .or_else(|| self.named_zero_arg_record(symbol))
            .or_else(|| self.named_zero_arg_quotient(binders, symbol))
            .or_else(|| self.instantiate_type_references(binders, symbol, &[]))
    }

    pub(super) fn apply_static_type(
        &mut self,
        binders: &[Binder<'syntax>],
        path: &[syntax_trees::identifier::Identifier],
        symbol: SymbolId,
        arguments: &[syntax_trees::expression::StaticMachineArgument],
    ) -> Option<TermHandle> {
        if let Some(wrapper) = foundation_wrapper(self.context, path) {
            let [argument] = arguments else {
                return None;
            };
            let ty = self.static_carrier_type(binders, argument)?;
            return Some(match wrapper {
                FoundationWrapper::Squash => self.signature.arena.insert(Term::Squash { ty }),
                FoundationWrapper::Box => self.signature.arena.insert(Term::Box { ty }),
            });
        }
        if let Some(intrinsic) = self.context.resolved.intrinsic(symbol.raw())
            && matches!(
                intrinsic,
                IntrinsicDeclaration::Strict | IntrinsicDeclaration::TypeWitness
            )
        {
            let [argument] = arguments else {
                return None;
            };
            return match intrinsic {
                IntrinsicDeclaration::Strict => {
                    let level = self.static_level(argument)?;
                    Some(self.signature.arena.insert(Term::Sort(Sort::Strict(level))))
                }
                IntrinsicDeclaration::TypeWitness => {
                    let level = self.static_level(argument)?;
                    Some(self.signature.arena.insert(Term::Sort(Sort::Type(level))))
                }
                _ => None,
            };
        }
        if self
            .definitions
            .binary_search_by_key(&symbol, |row| row.0)
            .is_ok()
        {
            return self.instantiate(binders, symbol, arguments);
        }
        if let Some(record_ty) = self.instantiate_record_static(binders, symbol, arguments) {
            return Some(record_ty);
        }
        if let Some(quotient_ty) = self.instantiate_quotient_static(binders, symbol, arguments) {
            return Some(quotient_ty);
        }
        let mut lowered = Vec::with_capacity(arguments.len());
        for argument in arguments {
            lowered.push(self.static_carrier_type(binders, argument)?);
        }
        self.named_data_type(binders, symbol, &lowered)
    }

    pub(super) fn reference_ty(
        &mut self,
        binders: &[Binder<'syntax>],
        reference: TypeReferenceHandle,
    ) -> Option<TermHandle> {
        let context = self.context;
        let syntax = context.syntax;
        if let TypeReferenceNode::StaticSelection(selection) =
            syntax.type_references.type_reference(reference)
            && let Some(wrapper) = foundation_wrapper(context, &selection.path)
        {
            let application = selection.application.as_ref()?;
            if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
                return None;
            }
            let [argument] = application.arguments.as_ref() else {
                return None;
            };
            let ty = self.static_carrier_type(binders, argument)?;
            return Some(match wrapper {
                FoundationWrapper::Squash => self.signature.arena.insert(Term::Squash { ty }),
                FoundationWrapper::Box => self.signature.arena.insert(Term::Box { ty }),
            });
        }
        if let TypeReferenceNode::ConstExpression(expression) =
            syntax.type_references.type_reference(reference)
        {
            return self.term(binders, *expression, None, None).ok();
        }
        let symbol = context
            .resolved
            .type_symbol(context.dense_index, reference)?;
        if let Some(intrinsic) = context.resolved.intrinsic(symbol.raw()) {
            if matches!(
                intrinsic,
                IntrinsicDeclaration::Strict | IntrinsicDeclaration::TypeWitness
            ) {
                let sort = self.sort(reference, intrinsic)?;
                return Some(self.signature.arena.insert(Term::Sort(sort)));
            }
            if intrinsic == IntrinsicDeclaration::ProofEmpty {
                return Some(self.signature.arena.insert(Term::Empty));
            }
        }
        match syntax.type_references.type_reference(reference) {
            TypeReferenceNode::Named(identifier) => {
                if identifier.as_str(syntax) == "bool" {
                    return Some(self.signature.arena.insert(Term::Two));
                }
                self.named_type_or_variable(binders, symbol)
            }
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                lifetime_arguments,
            } if lifetime_arguments.is_empty() => {
                let arg_handles = syntax.type_references.type_reference_handles(*arguments);
                if let Some(wrapper) = foundation_wrapper(context, std::slice::from_ref(base_name))
                {
                    let [arg_ref] = arg_handles else {
                        return None;
                    };
                    let ty = self.reference_ty(binders, *arg_ref)?;
                    return Some(match wrapper {
                        FoundationWrapper::Squash => {
                            self.signature.arena.insert(Term::Squash { ty })
                        }
                        FoundationWrapper::Box => self.signature.arena.insert(Term::Box { ty }),
                    });
                }
                if self
                    .definitions
                    .binary_search_by_key(&symbol, |row| row.0)
                    .is_ok()
                {
                    return self.instantiate_type_references(binders, symbol, arg_handles);
                }
                if let Some(record_ty) =
                    self.instantiate_record_type_references(binders, symbol, arg_handles)
                {
                    return Some(record_ty);
                }
                if let Some(quotient_ty) =
                    self.instantiate_quotient_type_references(binders, symbol, arg_handles)
                {
                    return Some(quotient_ty);
                }
                let mut lowered_args = Vec::with_capacity(arg_handles.len());
                for &arg_ref in arg_handles {
                    lowered_args.push(self.reference_ty(binders, arg_ref)?);
                }
                self.named_data_type(binders, symbol, &lowered_args)
            }
            TypeReferenceNode::StaticSelection(selection) => {
                if let Some(application) = &selection.application {
                    if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
                        return None;
                    }
                    return self.apply_static_type(
                        binders,
                        &selection.path,
                        symbol,
                        &application.arguments,
                    );
                }
                self.named_type_or_variable(binders, symbol)
            }
            _ => None,
        }
    }

    fn ty(
        &mut self,
        binders: &mut Vec<Binder<'syntax>>,
        handle: MathematicalTypeHandle,
    ) -> Option<TermHandle> {
        let context = self.context;
        let syntax = context.syntax;
        match syntax.items.mathematical_type(handle) {
            MathematicalTypeNode::Ordinary(reference) => self.reference_ty(binders, *reference),
            MathematicalTypeNode::Arrow {
                binder,
                domain,
                codomain,
            } => {
                let domain = self.ty(binders, *domain)?;
                // An unnamed arrow still shifts every outer variable by one.
                let symbol = match binder {
                    Some(name) => Some(context.resolved.parameter_symbol(name.source_span())?),
                    None => None,
                };
                binders.push(Binder {
                    symbol,
                    pattern_name: None,
                    ty: domain,
                    kind: BinderKind::Parameter,
                });
                let parent = self.scope;
                self.bind_name(domain, binder.as_ref().map(|name| name.as_str(syntax)));
                let codomain = self.ty(binders, *codomain)?;
                self.scope = parent;
                binders.pop();
                Some(self.signature.arena.insert(Term::Pi { domain, codomain }))
            }
            MathematicalTypeNode::Application { callee, arguments } => {
                if let MathematicalTypeNode::Ordinary(reference) =
                    syntax.items.mathematical_type(*callee)
                    && let Some(symbol) = context
                        .resolved
                        .type_symbol(context.dense_index, *reference)
                    && context.resolved.intrinsic(symbol.raw())
                        == Some(IntrinsicDeclaration::Identity)
                {
                    let carrier = match syntax.type_references.type_reference(*reference) {
                        TypeReferenceNode::Generic {
                            arguments: type_args,
                            lifetime_arguments,
                            ..
                        } if lifetime_arguments.is_empty() => {
                            let [carrier_ref] =
                                syntax.type_references.type_reference_handles(*type_args)
                            else {
                                return None;
                            };
                            self.reference_ty(binders, *carrier_ref)?
                        }
                        TypeReferenceNode::StaticSelection(selection) => {
                            let application = selection.application.as_ref()?;
                            if !application.lifetime_arguments.is_empty()
                                || application.member.is_valid()
                            {
                                return None;
                            }
                            let [carrier_arg] = application.arguments.as_ref() else {
                                return None;
                            };
                            self.static_carrier_type(binders, carrier_arg)?
                        }
                        _ => return None,
                    };
                    let [left_expr, right_expr] = syntax.expressions.expression_handles(*arguments)
                    else {
                        return None;
                    };
                    let left = self.term(binders, *left_expr, Some(carrier), None).ok()?;
                    let right = self.term(binders, *right_expr, Some(carrier), None).ok()?;
                    return Some(self.signature.arena.insert(Term::Id {
                        ty: carrier,
                        left,
                        right,
                    }));
                }
                let function = self.ty(binders, *callee)?;
                self.apply(
                    binders,
                    function,
                    syntax.expressions.expression_handles(*arguments),
                )
                .ok()
            }
        }
    }

    fn term(
        &mut self,
        binders: &[Binder<'syntax>],
        handle: ExpressionHandle,
        expected: Option<TermHandle>,
        recursive_definition: Option<SymbolId>,
    ) -> Checked<TermHandle> {
        let context = self.context;
        let expressions = &context.syntax.expressions;
        match expressions.expression(handle) {
            ExpressionNode::Match(matched) => {
                self.named_match(binders, *matched, expected, recursive_definition)
            }
            ExpressionNode::StructLiteral(literal) => self.named_constructor(
                binders,
                handle,
                expressions.struct_literal(*literal),
                expected,
            ),
            ExpressionNode::Member(member_handle) => {
                let member = expressions.member(*member_handle);
                if let ExpressionNode::SavedSubject(saved) = expressions.expression(member.receiver)
                {
                    let member_name = member.member.as_str(context.syntax);
                    if let Some(distance) = binders.iter().rev().position(|binder| {
                        matches!(
                            binder.kind,
                            BinderKind::Field {
                                capture,
                                pattern_head,
                                field_index,
                                field_name,
                            } if capture == saved.capture
                                && pattern_head == saved.pattern_head
                                && match member.position {
                                    Some(pos) => field_index == pos,
                                    None => field_name == member_name,
                                }
                        )
                    }) {
                        return Ok(self.signature.arena.insert(Term::Variable(
                            u32::try_from(distance).map_err(|_| {
                                Unserved::Expression("field binder distance").at_machine(self.entry)
                            })?,
                        )));
                    }
                    return Err(Unserved::Expression(
                        "field is not bound by the current mathematical match arm",
                    )
                    .at_machine(self.entry));
                }
                self.named_record_projection(binders, member)
            }
            ExpressionNode::TypeExpression(type_ref) => {
                self.reference_ty(binders, *type_ref).ok_or_else(|| {
                    Unserved::Expression("named implication type expression").at_machine(self.entry)
                })
            }
            ExpressionNode::Cast(cast_handle) => {
                let cast = expressions.cast(*cast_handle);
                self.quotient_projection(binders, cast)
            }
            ExpressionNode::Boolean(value) => {
                Ok(self
                    .signature
                    .arena
                    .insert(if *value { Term::TwoOne } else { Term::TwoZero }))
            }
            ExpressionNode::Name {
                members,
                application,
            } => {
                let path = expressions.identifier_path_members(*members);
                if path.is_empty() {
                    return Err(
                        Unserved::Expression("named implication proof term").at_machine(self.entry)
                    );
                }
                if let Some(wrapper) = foundation_wrapper(context, path) {
                    let Some(app) = application else {
                        return Err(Unserved::Expression("named implication proof term")
                            .at_machine(self.entry));
                    };
                    if !app.lifetime_arguments.is_empty() || app.member.is_valid() {
                        return Err(Unserved::Expression("named implication proof term")
                            .at_machine(self.entry));
                    }
                    let [argument] = app.arguments.as_ref() else {
                        return Err(Unserved::Expression("named implication proof term")
                            .at_machine(self.entry));
                    };
                    let ty = self.static_carrier_type(binders, argument).ok_or_else(|| {
                        Unserved::Expression("named implication proof term").at_machine(self.entry)
                    })?;
                    return Ok(match wrapper {
                        FoundationWrapper::Squash => {
                            self.signature.arena.insert(Term::Squash { ty })
                        }
                        FoundationWrapper::Box => self.signature.arena.insert(Term::Box { ty }),
                    });
                }
                let symbol = context
                    .resolved
                    .expression_symbol(context.dense_index, handle)
                    .ok_or_else(|| {
                        Unserved::Expression("named implication proof term").at_machine(self.entry)
                    })?;
                if application.is_none()
                    && let Some((owner, ordinal)) = context.resolved.variant_owner(symbol)
                {
                    return self.named_unit_constructor(binders, expected, owner, ordinal as usize);
                }
                match application {
                    None => {
                        if path.len() == 1 {
                            let spelling = path[0].as_str(context.syntax);
                            self.variable_with_name(binders, symbol, Some(spelling))
                                .or_else(|| {
                                    (context.resolved.intrinsic(symbol.raw())
                                        == Some(IntrinsicDeclaration::ProofEmpty))
                                    .then(|| self.signature.arena.insert(Term::Empty))
                                })
                                .or_else(|| self.named_data_type(binders, symbol, &[]))
                                .or_else(|| self.named_zero_arg_record(symbol))
                                .or_else(|| self.named_zero_arg_quotient(binders, symbol))
                                .ok_or_else(|| {
                                    Unserved::Expression("named implication proof term")
                                        .at_machine(self.entry)
                                })
                        } else {
                            self.named_type_or_variable(binders, symbol).ok_or_else(|| {
                                Unserved::Expression("named implication proof term")
                                    .at_machine(self.entry)
                            })
                        }
                    }
                    Some(app) if app.lifetime_arguments.is_empty() && !app.member.is_valid() => {
                        self.apply_static_type(binders, path, symbol, &app.arguments)
                            .ok_or_else(|| {
                                Unserved::Expression("named implication proof term")
                                    .at_machine(self.entry)
                            })
                    }
                    _ => {
                        Err(Unserved::Expression("named implication proof term")
                            .at_machine(self.entry))
                    }
                }
            }
            ExpressionNode::Call(_) => {
                let call = expressions.call(handle);
                if let Some(result) = self.quotient_evidence_call(binders, call) {
                    return result;
                }
                // The parser marks even a single unqualified name as static.
                // Reject receivers, then resolve names through the binder table.
                if !call.callee.is_valid()
                    || call.receiver.is_valid()
                    || call.is_runtime_invoke
                    || !call.lifetime_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                    || call
                        .operational_acknowledgement
                        .has_waiting_acknowledgement()
                {
                    return Err(
                        Unserved::Expression("named implication proof term").at_machine(self.entry)
                    );
                }
                let (direct_callee, static_arguments): (
                    Option<SymbolId>,
                    &[syntax_trees::expression::StaticMachineArgument],
                ) = match expressions.expression(call.callee) {
                    ExpressionNode::Name {
                        members,
                        application: None,
                    } if !expressions.identifier_path_members(*members).is_empty() => (
                        context
                            .resolved
                            .expression_symbol(context.dense_index, call.callee),
                        &call.machine_arguments,
                    ),
                    ExpressionNode::Name {
                        members,
                        application: Some(application),
                    } if !expressions.identifier_path_members(*members).is_empty()
                        && call.machine_arguments.is_empty()
                        && application.lifetime_arguments.is_empty()
                        && !application.member.is_valid() =>
                    {
                        (
                            context
                                .resolved
                                .expression_symbol(context.dense_index, call.callee),
                            &application.arguments,
                        )
                    }
                    _ => (None, &call.machine_arguments),
                };
                if let Some(callee_symbol) = direct_callee {
                    if let Some(intrinsic) = context.resolved.intrinsic(callee_symbol.raw()) {
                        if intrinsic == IntrinsicDeclaration::Identity {
                            let [type_argument] = static_arguments else {
                                return Err(Unserved::Expression(
                                    "identity needs its carrier type",
                                )
                                .at_machine(self.entry));
                            };
                            let [left_expr, right_expr] =
                                expressions.expression_handles(call.arguments)
                            else {
                                return Err(Unserved::Expression("identity needs both endpoints")
                                    .at_machine(self.entry));
                            };
                            let carrier = self
                                .static_carrier_type(binders, type_argument)
                                .ok_or_else(|| {
                                    Unserved::Expression("identity needs its carrier type")
                                        .at_machine(self.entry)
                                })?;
                            let left = self.term(binders, *left_expr, Some(carrier), None)?;
                            let right = self.term(binders, *right_expr, Some(carrier), None)?;
                            return Ok(self.signature.arena.insert(Term::Id {
                                ty: carrier,
                                left,
                                right,
                            }));
                        }
                        if is_proof_foundation_operation(intrinsic) {
                            return self.lower_proof_foundation_call(
                                binders,
                                intrinsic,
                                static_arguments,
                                expressions.expression_handles(call.arguments),
                                expected,
                            );
                        }
                    }
                    if callee_symbol == self.current_definition {
                        return self.named_recursive_call(binders, call);
                    }
                }
                let function = if static_arguments.is_empty() {
                    self.term(binders, call.callee, None, None)?
                } else {
                    let symbol = direct_callee.ok_or_else(|| {
                        Unserved::Expression("named implication proof term").at_machine(self.entry)
                    })?;
                    self.instantiate(binders, symbol, static_arguments)
                        .ok_or_else(|| {
                            Unserved::Expression("named implication proof term")
                                .at_machine(self.entry)
                        })?
                };
                self.apply(
                    binders,
                    function,
                    expressions.expression_handles(call.arguments),
                )
            }
            _ => Err(Unserved::Expression("named implication proof term").at_machine(self.entry)),
        }
    }

    fn lower_proof_foundation_call(
        &mut self,
        binders: &[Binder<'syntax>],
        intrinsic: IntrinsicDeclaration,
        static_arguments: &[syntax_trees::expression::StaticMachineArgument],
        arguments: &[ExpressionHandle],
        expected: Option<TermHandle>,
    ) -> Checked<TermHandle> {
        match intrinsic {
            IntrinsicDeclaration::ProofAbsurd => {
                let [contradiction_expression] = arguments else {
                    return Err(Unserved::Expression(
                        "absurd requires one Empty contradiction argument",
                    )
                    .at_machine(self.entry));
                };
                let target_type = match static_arguments {
                    [] => expected.ok_or_else(|| {
                        Unserved::Expression(
                            "absurd requires an explicit or expected mathematical target type",
                        )
                        .at_machine(self.entry)
                    })?,
                    [type_argument] => self
                        .static_carrier_type(binders, type_argument)
                        .ok_or_else(|| {
                            Unserved::Expression("absurd target type is not a mathematical type")
                                .at_machine(self.entry)
                        })?,
                    _ => {
                        return Err(Unserved::Expression(
                            "absurd accepts at most one explicit target type argument",
                        )
                        .at_machine(self.entry));
                    }
                };
                let empty_type = self.signature.arena.insert(Term::Empty);
                let scrutinee =
                    self.term(binders, *contradiction_expression, Some(empty_type), None)?;
                Ok(self.signature.arena.insert(Term::EmptyEliminate {
                    ty: target_type,
                    scrutinee,
                }))
            }
            IntrinsicDeclaration::ProofBoxIntro => {
                let [evidence_expression] = arguments else {
                    return Err(Unserved::Expression("box requires one evidence argument")
                        .at_machine(self.entry));
                };
                let explicit_claim = match static_arguments {
                    [] => None,
                    [type_argument] => Some(
                        self.static_carrier_type(binders, type_argument)
                            .ok_or_else(|| {
                                Unserved::Expression("box claim type is not a mathematical type")
                                    .at_machine(self.entry)
                            })?,
                    ),
                    _ => {
                        return Err(Unserved::Expression(
                            "box accepts at most one explicit claim type argument",
                        )
                        .at_machine(self.entry));
                    }
                };
                let expected_claim = explicit_claim.or_else(|| {
                    let expected_ty = expected?;
                    let normalized = self.whnf_in_context(binders, expected_ty)?;
                    match self.signature.arena.get(normalized) {
                        Term::Box { ty } => Some(ty),
                        _ => None,
                    }
                });
                let evidence = self.term(binders, *evidence_expression, expected_claim, None)?;
                let claim_type = match expected_claim {
                    Some(claim) => claim,
                    None => self
                        .infer_type_in_context(binders, evidence)
                        .ok_or_else(|| {
                            Unserved::Expression("box needs an explicit or inferable claim type")
                                .at_machine(self.entry)
                        })?,
                };
                Ok(self.signature.arena.insert(Term::BoxIntro {
                    ty: claim_type,
                    value: evidence,
                }))
            }
            IntrinsicDeclaration::ProofUnbox => {
                let [boxed_expression] = arguments else {
                    return Err(Unserved::Expression("unbox requires one Box argument")
                        .at_machine(self.entry));
                };
                let expected_claim = match static_arguments {
                    [] => expected,
                    [type_argument] => Some(
                        self.static_carrier_type(binders, type_argument)
                            .ok_or_else(|| {
                                Unserved::Expression("unbox claim type is not a mathematical type")
                                    .at_machine(self.entry)
                            })?,
                    ),
                    _ => {
                        return Err(Unserved::Expression(
                            "unbox accepts at most one explicit claim type argument",
                        )
                        .at_machine(self.entry));
                    }
                };
                let expected_boxed =
                    expected_claim.map(|ty| self.signature.arena.insert(Term::Box { ty }));
                let scrutinee = self.term(binders, *boxed_expression, expected_boxed, None)?;
                let scrutinee_type = self
                    .infer_whnf_type_in_context(binders, scrutinee)
                    .ok_or_else(|| {
                        Unserved::Expression("unbox requires a Box argument").at_machine(self.entry)
                    })?;
                let Term::Box { ty: claim_type } = self.signature.arena.get(scrutinee_type) else {
                    return Err(Unserved::Expression("unbox requires a Box argument")
                        .at_machine(self.entry));
                };
                Ok(self.open_strict_result(claim_type, scrutinee_type, scrutinee))
            }
            IntrinsicDeclaration::ProofOpenBox => {
                let [boxed_expression, motive_expression, prove_expression] = arguments else {
                    return Err(Unserved::Expression(
                        "open_box requires boxed, motive, and prove arguments",
                    )
                    .at_machine(self.entry));
                };
                let expected_boxed = match static_arguments {
                    [] => None,
                    [type_argument] => {
                        let claim = self
                            .static_carrier_type(binders, type_argument)
                            .ok_or_else(|| {
                                Unserved::Expression(
                                    "open_box claim type is not a mathematical type",
                                )
                                .at_machine(self.entry)
                            })?;
                        Some(self.signature.arena.insert(Term::Box { ty: claim }))
                    }
                    _ => {
                        return Err(Unserved::Expression(
                            "open_box accepts at most one explicit claim type argument",
                        )
                        .at_machine(self.entry));
                    }
                };
                let scrutinee = self.term(binders, *boxed_expression, expected_boxed, None)?;
                let motive = self.term(binders, *motive_expression, None, None)?;
                let expected_prove = self
                    .infer_whnf_type_in_context(binders, scrutinee)
                    .and_then(
                        |scrutinee_type| match self.signature.arena.get(scrutinee_type) {
                            Term::Box { ty: claim_type } => {
                                let shifted_motive = mathematical_kernel::shift(
                                    &mut self.signature.arena,
                                    motive,
                                    0,
                                    1,
                                );
                                let shifted_claim = mathematical_kernel::shift(
                                    &mut self.signature.arena,
                                    claim_type,
                                    0,
                                    1,
                                );
                                let bound_evidence = self.signature.arena.insert(Term::Variable(0));
                                let boxed_evidence = self.signature.arena.insert(Term::BoxIntro {
                                    ty: shifted_claim,
                                    value: bound_evidence,
                                });
                                let codomain = self.signature.arena.insert(Term::Apply {
                                    function: shifted_motive,
                                    argument: boxed_evidence,
                                });
                                Some(self.signature.arena.insert(Term::Pi {
                                    domain: claim_type,
                                    codomain,
                                }))
                            }
                            _ => None,
                        },
                    );
                let body = self.term(binders, *prove_expression, expected_prove, None)?;
                Ok(self.signature.arena.insert(Term::BoxEliminate {
                    motive,
                    body,
                    scrutinee,
                }))
            }
            IntrinsicDeclaration::ProofSquashIntro => {
                let [witness_expression] = arguments else {
                    return Err(Unserved::Expression("squash requires one witness argument")
                        .at_machine(self.entry));
                };
                let explicit_carrier = match static_arguments {
                    [] => None,
                    [type_argument] => Some(
                        self.static_carrier_type(binders, type_argument)
                            .ok_or_else(|| {
                                Unserved::Expression(
                                    "squash carrier type is not a mathematical type",
                                )
                                .at_machine(self.entry)
                            })?,
                    ),
                    _ => {
                        return Err(Unserved::Expression(
                            "squash accepts at most one explicit carrier type argument",
                        )
                        .at_machine(self.entry));
                    }
                };
                let expected_carrier = explicit_carrier.or_else(|| {
                    let expected_ty = expected?;
                    let normalized = self.whnf_in_context(binders, expected_ty)?;
                    match self.signature.arena.get(normalized) {
                        Term::Squash { ty } => Some(ty),
                        _ => None,
                    }
                });
                let witness = self.term(binders, *witness_expression, expected_carrier, None)?;
                let carrier_type = match expected_carrier {
                    Some(carrier) => carrier,
                    None => self
                        .infer_type_in_context(binders, witness)
                        .ok_or_else(|| {
                            Unserved::Expression(
                                "squash needs an explicit or inferable carrier type",
                            )
                            .at_machine(self.entry)
                        })?,
                };
                Ok(self.signature.arena.insert(Term::SquashIntro {
                    ty: carrier_type,
                    value: witness,
                }))
            }
            IntrinsicDeclaration::ProofOpenSquash => {
                let [present_expression, prove_expression] = arguments else {
                    return Err(Unserved::Expression(
                        "open_squash requires present and prove arguments",
                    )
                    .at_machine(self.entry));
                };
                let (explicit_carrier, explicit_goal) = match static_arguments {
                    [] => (None, None),
                    [goal_argument] => (
                        None,
                        Some(
                            self.static_carrier_type(binders, goal_argument)
                                .ok_or_else(|| {
                                    Unserved::Expression(
                                        "open_squash target type is not a mathematical type",
                                    )
                                    .at_machine(self.entry)
                                })?,
                        ),
                    ),
                    [carrier_argument, goal_argument] => (
                        Some(
                            self.static_carrier_type(binders, carrier_argument)
                                .ok_or_else(|| {
                                    Unserved::Expression(
                                        "open_squash carrier type is not a mathematical type",
                                    )
                                    .at_machine(self.entry)
                                })?,
                        ),
                        Some(
                            self.static_carrier_type(binders, goal_argument)
                                .ok_or_else(|| {
                                    Unserved::Expression(
                                        "open_squash target type is not a mathematical type",
                                    )
                                    .at_machine(self.entry)
                                })?,
                        ),
                    ),
                    _ => {
                        return Err(Unserved::Expression(
                            "open_squash accepts at most two explicit type arguments",
                        )
                        .at_machine(self.entry));
                    }
                };
                let expected_present =
                    explicit_carrier.map(|ty| self.signature.arena.insert(Term::Squash { ty }));
                let scrutinee = self.term(binders, *present_expression, expected_present, None)?;
                let carrier_type = explicit_carrier.or_else(|| {
                    let scrutinee_type = self.infer_whnf_type_in_context(binders, scrutinee)?;
                    match self.signature.arena.get(scrutinee_type) {
                        Term::Squash { ty } => Some(ty),
                        _ => None,
                    }
                });
                let goal_type = explicit_goal.or(expected);
                let (proposition, function) = match goal_type {
                    Some(proposition) => {
                        let expected_prove = carrier_type.map(|carrier| {
                            let shifted_goal = mathematical_kernel::shift(
                                &mut self.signature.arena,
                                proposition,
                                0,
                                1,
                            );
                            self.signature.arena.insert(Term::Pi {
                                domain: carrier,
                                codomain: shifted_goal,
                            })
                        });
                        let function =
                            self.term(binders, *prove_expression, expected_prove, None)?;
                        (proposition, function)
                    }
                    None => {
                        let function = self.term(binders, *prove_expression, None, None)?;
                        let function_type = self
                            .infer_whnf_type_in_context(binders, function)
                            .ok_or_else(|| {
                                Unserved::Expression(
                                    "open_squash requires an explicit or expected strict target proposition",
                                )
                                .at_machine(self.entry)
                            })?;
                        let Term::Pi { codomain, .. } = self.signature.arena.get(function_type)
                        else {
                            return Err(Unserved::Expression(
                                "open_squash prove handler must be a mathematical function",
                            )
                            .at_machine(self.entry));
                        };
                        if inductives::term_mentions_var(&self.signature.arena, codomain, 0) {
                            return Err(Unserved::Expression(
                                "open_squash requires an explicit or expected non-dependent strict target proposition",
                            )
                            .at_machine(self.entry));
                        }
                        let proposition = mathematical_kernel::substitute(
                            &mut self.signature.arena,
                            codomain,
                            scrutinee,
                        );
                        (proposition, function)
                    }
                };
                Ok(self.signature.arena.insert(Term::SquashEliminate {
                    proposition,
                    function,
                    scrutinee,
                }))
            }
            IntrinsicDeclaration::ProofReflexivity => {
                let [value_expression] = arguments else {
                    return Err(
                        Unserved::Expression("reflexivity requires one value argument")
                            .at_machine(self.entry),
                    );
                };
                let explicit_carrier = match static_arguments {
                    [] => None,
                    [type_argument] => Some(
                        self.static_carrier_type(binders, type_argument)
                            .ok_or_else(|| {
                                Unserved::Expression(
                                    "reflexivity carrier type is not a mathematical type",
                                )
                                .at_machine(self.entry)
                            })?,
                    ),
                    _ => {
                        return Err(Unserved::Expression(
                            "reflexivity accepts at most one explicit carrier type argument",
                        )
                        .at_machine(self.entry));
                    }
                };
                let expected_carrier = explicit_carrier.or_else(|| {
                    let expected_ty = expected?;
                    let normalized = self.whnf_in_context(binders, expected_ty)?;
                    match self.signature.arena.get(normalized) {
                        Term::Id { ty, .. } => Some(ty),
                        _ => None,
                    }
                });
                let value = self.term(binders, *value_expression, expected_carrier, None)?;
                let carrier_type = match expected_carrier {
                    Some(carrier) => carrier,
                    None => self.infer_type_in_context(binders, value).ok_or_else(|| {
                        Unserved::Expression(
                            "reflexivity needs an explicit or inferable carrier type",
                        )
                        .at_machine(self.entry)
                    })?,
                };
                Ok(self.signature.arena.insert(Term::Refl {
                    ty: carrier_type,
                    value,
                }))
            }
            IntrinsicDeclaration::ProofEliminateIdentity => {
                if !static_arguments.is_empty() {
                    return Err(Unserved::Expression(
                        "eliminate_identity does not accept explicit type arguments",
                    )
                    .at_machine(self.entry));
                }
                let [equality_expression, motive_expression, base_expression] = arguments else {
                    return Err(Unserved::Expression(
                        "eliminate_identity requires equality, motive, and base arguments",
                    )
                    .at_machine(self.entry));
                };
                let equality = self.term(binders, *equality_expression, None, None)?;
                let equality_type = self
                    .infer_whnf_type_in_context(binders, equality)
                    .ok_or_else(|| {
                        Unserved::Expression("eliminate_identity requires an Identity proof")
                            .at_machine(self.entry)
                    })?;
                let Term::Id {
                    ty: carrier,
                    left: start,
                    right: endpoint,
                } = self.signature.arena.get(equality_type)
                else {
                    return Err(Unserved::Expression(
                        "eliminate_identity requires an Identity proof",
                    )
                    .at_machine(self.entry));
                };
                let motive = self.term(binders, *motive_expression, None, None)?;
                let refl_start = self.signature.arena.insert(Term::Refl {
                    ty: carrier,
                    value: start,
                });
                let motive_at_start = self.signature.arena.insert(Term::Apply {
                    function: motive,
                    argument: start,
                });
                let base_expected = self.signature.arena.insert(Term::Apply {
                    function: motive_at_start,
                    argument: refl_start,
                });
                let base = self.term(binders, *base_expression, Some(base_expected), None)?;
                let is_strict_motive = self
                    .infer_whnf_type_in_context(binders, base_expected)
                    .is_some_and(|sort_term| {
                        matches!(
                            self.signature.arena.get(sort_term),
                            Term::Sort(Sort::Strict(_))
                        )
                    });
                if is_strict_motive {
                    let carrier_at_target =
                        mathematical_kernel::shift(&mut self.signature.arena, carrier, 0, 1);
                    let start_at_target =
                        mathematical_kernel::shift(&mut self.signature.arena, start, 0, 1);
                    let target_var_at_1 = self.signature.arena.insert(Term::Variable(0));
                    let proof_domain = self.signature.arena.insert(Term::Id {
                        ty: carrier_at_target,
                        left: start_at_target,
                        right: target_var_at_1,
                    });
                    let motive_at_inner =
                        mathematical_kernel::shift(&mut self.signature.arena, motive, 0, 2);
                    let target_var_at_2 = self.signature.arena.insert(Term::Variable(1));
                    let proof_var_at_2 = self.signature.arena.insert(Term::Variable(0));
                    let applied_target = self.signature.arena.insert(Term::Apply {
                        function: motive_at_inner,
                        argument: target_var_at_2,
                    });
                    let applied_proof = self.signature.arena.insert(Term::Apply {
                        function: applied_target,
                        argument: proof_var_at_2,
                    });
                    let boxed_body = self.signature.arena.insert(Term::Box { ty: applied_proof });
                    let inner_lambda = self.signature.arena.insert(Term::Lambda {
                        domain: proof_domain,
                        body: boxed_body,
                    });
                    let boxed_motive = self.signature.arena.insert(Term::Lambda {
                        domain: carrier,
                        body: inner_lambda,
                    });
                    let boxed_base = self.signature.arena.insert(Term::BoxIntro {
                        ty: base_expected,
                        value: base,
                    });
                    let boxed_elim = self.signature.arena.insert(Term::IdEliminate {
                        motive: boxed_motive,
                        base: boxed_base,
                        endpoint,
                        proof: equality,
                    });
                    let motive_at_endpoint = self.signature.arena.insert(Term::Apply {
                        function: motive,
                        argument: endpoint,
                    });
                    let result_at_endpoint = self.signature.arena.insert(Term::Apply {
                        function: motive_at_endpoint,
                        argument: equality,
                    });
                    let boxed_result = self.signature.arena.insert(Term::Box {
                        ty: result_at_endpoint,
                    });
                    Ok(self.open_strict_result(result_at_endpoint, boxed_result, boxed_elim))
                } else {
                    Ok(self.signature.arena.insert(Term::IdEliminate {
                        motive,
                        base,
                        endpoint,
                        proof: equality,
                    }))
                }
            }
            IntrinsicDeclaration::ProofMaximumLevel => Err(Unserved::Expression(
                "maximum_level is only valid in universe level positions",
            )
            .at_machine(self.entry)),
            _ => Err(
                Unserved::Expression("unsupported proof foundation operation")
                    .at_machine(self.entry),
            ),
        }
    }
}
