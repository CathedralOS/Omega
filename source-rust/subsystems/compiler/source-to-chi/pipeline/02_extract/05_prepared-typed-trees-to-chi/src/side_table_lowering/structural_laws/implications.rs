// Named implications are transparent definitions. Preserve the written result
// separately from the body so Stage 06 must check the latter against the former.
use super::*;
use mathematical_kernel::{PlainData, PlainField};
use symbol_resolved_trees::side_table::{IntrinsicDeclaration, SymbolId};
use syntax_trees::item::{
    MathematicalDefinitionBody, MathematicalParameterHandle, MathematicalTypeHandle,
    MathematicalTypeNode,
};
use syntax_trees::types::TypeReferenceNode;
use terminal_check_tables::mathematics::{
    ArgumentBinder, ArgumentSite, AssumptionIdentity, MathematicalExportSelection,
    SelectedMathematicalExport,
};
mod eligibility;
mod inductives;
pub(super) mod parameters;
mod quotients;
mod records;
use inductives::{ActiveMutualEntry, InductiveBlock, PendingInductiveBlock};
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

pub(super) fn is_boolean_type_id(
    context: &SideTableContext<'_>,
    type_id: typed_trees::side_table::TypeId,
) -> bool {
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return false;
    };
    match row.kind {
        typed_trees::side_table::TypeKind::Bool => true,
        typed_trees::side_table::TypeKind::GenericInstance => {
            context.resolved.intrinsic(row.data_first) == Some(IntrinsicDeclaration::Boolean)
        }
        _ => false,
    }
}

fn is_boolean_symbol_depth(context: &SideTableContext<'_>, symbol: SymbolId, depth: u8) -> bool {
    if depth == 0 {
        return false;
    }
    if context.resolved.intrinsic(symbol.raw()) == Some(IntrinsicDeclaration::Boolean) {
        return true;
    }
    if context
        .typed
        .symbol_type(symbol.zero_based_index() as u32)
        .is_some_and(|type_id| is_boolean_type_id(context, type_id))
    {
        return true;
    }
    if let Some(item_handle) = context.item_for_symbol(symbol.raw())
        && let Item::TypeAlias(alias) = context.syntax.items.item(item_handle)
        && alias.type_parameters.is_empty()
        && alias.expansion.is_valid()
    {
        return is_boolean_type_reference_depth(context, alias.expansion, depth - 1);
    }
    false
}

fn is_boolean_type_reference_depth(
    context: &SideTableContext<'_>,
    reference: TypeReferenceHandle,
    depth: u8,
) -> bool {
    if depth == 0 || !reference.is_valid() {
        return false;
    }
    if context
        .type_reference_type(reference)
        .is_some_and(|type_id| is_boolean_type_id(context, type_id))
    {
        return true;
    }
    let Some(symbol) = context.resolved.type_symbol(context.dense_index, reference) else {
        return false;
    };
    is_boolean_symbol_depth(context, symbol, depth - 1)
}

pub(super) fn is_boolean_symbol(context: &SideTableContext<'_>, symbol: SymbolId) -> bool {
    is_boolean_symbol_depth(context, symbol, 16)
}

pub(super) fn is_boolean_type_reference(
    context: &SideTableContext<'_>,
    reference: TypeReferenceHandle,
) -> bool {
    is_boolean_type_reference_depth(context, reference, 16)
}

pub(super) fn is_boolean_expression(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> bool {
    context
        .dense_index
        .expression_slot(expression)
        .and_then(|slot| context.typed.expression_type(slot))
        .is_some_and(|type_id| is_boolean_type_id(context, type_id))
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
        index_positions: Vec<Option<usize>>,
        child_indices: Vec<TermHandle>,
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
    subject_sources: Option<&[bool]>,
    selected_exports: &[MathematicalExportSelection],
    signature: &mut MathematicalSignature,
    entry: MachineId,
    collect_mathematics: bool,
) -> Checked<()> {
    let syntax = context.syntax;
    let ordered_groups = eligibility::ordered_eligible_definition_groups(
        context,
        subject_sources,
        collect_mathematics,
        selected_exports,
        entry,
    )?;
    if ordered_groups.is_empty() {
        if !selected_exports.is_empty() {
            return Err(Unserved::Declaration(
                "selected mathematical export was not elaborated into the mathematical signature",
            )
            .at_machine(entry));
        }
        return Ok(());
    }
    let has_kernel_definitions = ordered_groups
        .iter()
        .any(|group| group.iter().any(|&(_, _, contract)| contract.is_none()));
    if has_kernel_definitions && !collect_mathematics {
        return Err(
            Unserved::Type("a named implication requires the mathematical signature")
                .at_machine(entry),
        );
    }

    // Only earlier kernel declarations become available for applications.
    // Keep dependency-sorted SCC order for emission and a sorted index for symbol lookups.
    let mut definitions: Vec<_> = ordered_groups
        .iter()
        .flat_map(|group| {
            group
                .iter()
                .filter(|&&(_, _, contract)| contract.is_none())
                .map(|&(symbol, _, _)| (symbol, None))
        })
        .collect();
    definitions.sort_unstable_by_key(|row| row.0.raw());
    let mut assumption_identities: Vec<(u32, AssumptionIdentity)> =
        signature.assumption_identities.to_vec();
    let mut layouts = Vec::new();
    let mut levels = Vec::new();
    let mut sort_binders = Vec::new();
    let mut blocks: Vec<InductiveBlock<'_>> = Vec::new();
    let mut pending_block: Option<PendingInductiveBlock> = None;
    let mut records: Vec<DependentRecord<'_>> = Vec::new();

    for group in ordered_groups {
        if group.len() > 1 {
            if group.iter().any(|&(_, _, contract)| contract.is_some()) {
                let (_, source, _) = group[0];
                let (name, span) = match source {
                    eligibility::MathDeclarationSource::Definition(handle) => {
                        let definition = syntax.root_mathematical_definition(handle);
                        (
                            definition.name.as_str(syntax),
                            definition.name.source_span(),
                        )
                    }
                    eligibility::MathDeclarationSource::BoundaryAssumption(handle) => {
                        match syntax.root_item(handle) {
                            Item::Machine(machine) => {
                                (machine.name.as_str(syntax), machine.name.source_span())
                            }
                            _ => ("", source_text::SourceSpan::default()),
                        }
                    }
                };
                return Err(crate::reject(
                    entry,
                    crate::SourceOrigin::of(span),
                    format!(
                        "mutually recursive contract mathematical definition `{name}` is not supported"
                    ),
                ));
            }
            let kernel_group: Vec<_> = group
                .iter()
                .filter_map(|&(symbol, source, _)| match source {
                    eligibility::MathDeclarationSource::Definition(handle) => {
                        Some((symbol, handle))
                    }
                    eligibility::MathDeclarationSource::BoundaryAssumption(_) => None,
                })
                .collect();
            let mut reader = Reader {
                entry,
                current_definition: kernel_group[0].0,
                current_layout: 0..0,
                context,
                definitions: &mut definitions,
                levels: &mut levels,
                sort_binders: &mut sort_binders,
                layouts: &mut layouts,
                blocks: &mut blocks,
                pending_block: &mut pending_block,
                records: &mut records,
                signature,
                scope: None,
                active_mutual: Vec::new(),
                allow_self_field_lookup: false,
            };
            reader.elaborate_mutual_group(&kernel_group)?;
            continue;
        }
        let (symbol, source, contract_kind) = group[0];
        let (decl_name, decl_span, layout, level_arity, mut result, mut proof, domains) =
            match source {
                eligibility::MathDeclarationSource::BoundaryAssumption(item_handle) => {
                    if contract_kind.is_some() {
                        continue;
                    }
                    let Item::Machine(machine) = syntax.root_item(item_handle) else {
                        continue;
                    };
                    let Some(&entry_state) = syntax.items.state_handles(machine.states).first()
                    else {
                        continue;
                    };
                    let state = syntax.items.state(entry_state);
                    let parameters = syntax.items.state_parameters(state.parameters);
                    let generics_params = syntax.items.type_parameters(machine.type_parameters);
                    let mut binders = Vec::with_capacity(parameters.len());
                    levels.clear();
                    sort_binders.clear();
                    let mut reader = Reader {
                        entry,
                        current_definition: symbol,
                        current_layout: 0..0,
                        context,
                        definitions: &mut definitions,
                        levels: &mut levels,
                        sort_binders: &mut sort_binders,
                        layouts: &mut layouts,
                        blocks: &mut blocks,
                        pending_block: &mut pending_block,
                        records: &mut records,
                        signature,
                        scope: None,
                        active_mutual: Vec::new(),
                        allow_self_field_lookup: false,
                    };
                    let mut domains = Vec::new();
                    let layout = reader
                        .parameters(&mut binders, &mut domains, generics_params)
                        .ok_or_else(|| {
                            Unserved::Type("mathematical assumption static parameters")
                                .at_machine(entry)
                        })?;
                    reader.current_layout = layout.clone();
                    let level_arity = u32::try_from(reader.levels.len()).map_err(|_| {
                        Unserved::Type("mathematical assumption level arity").at_machine(entry)
                    })?;
                    domains.extend(reader.state_domains(&mut binders, parameters).ok_or_else(
                        || {
                            Unserved::Type("mathematical assumption parameter domain")
                                .at_machine(entry)
                        },
                    )?);
                    let result = reader
                        .reference_ty(&binders, state.return_type)
                        .ok_or_else(|| {
                            Unserved::Type("mathematical assumption result").at_machine(entry)
                        })?;
                    (
                        machine.name.as_str(syntax),
                        machine.name.source_span(),
                        layout,
                        level_arity,
                        result,
                        None,
                        domains,
                    )
                }
                eligibility::MathDeclarationSource::Definition(handle) => {
                    let definition = syntax.root_mathematical_definition(handle);
                    let parameters = syntax.items.mathematical_parameters(definition.parameters);
                    let generics_params = syntax.items.type_parameters(definition.type_parameters);
                    let body_and_inner = match definition.body {
                        MathematicalDefinitionBody::Definition(body) => Some((body, &[][..])),
                        MathematicalDefinitionBody::DependentArrow { binders, body } => {
                            Some((body, syntax.items.mathematical_parameters(binders)))
                        }
                        MathematicalDefinitionBody::Assumption => None,
                    };
                    let inner_len = body_and_inner.map_or(0, |(_, inner)| inner.len());
                    let mut binders = Vec::with_capacity(parameters.len() + inner_len);
                    levels.clear();
                    sort_binders.clear();
                    let sites_start = signature.argument_sources.sites.len();
                    let (layout, level_arity, result, proof, domains) = {
                        let mut reader = Reader {
                            entry,
                            current_definition: symbol,
                            current_layout: 0..0,
                            context,
                            definitions: &mut definitions,
                            levels: &mut levels,
                            sort_binders: &mut sort_binders,
                            layouts: &mut layouts,
                            blocks: &mut blocks,
                            pending_block: &mut pending_block,
                            records: &mut records,
                            signature,
                            scope: None,
                            active_mutual: Vec::new(),
                            allow_self_field_lookup: false,
                        };
                        if let Some((body, kind)) = contract_kind {
                            if selected_exports
                                .iter()
                                .any(|selection| selection.symbol.arena_index() == symbol.raw())
                            {
                                return Err(crate::reject(
                                    entry,
                                    crate::SourceOrigin::of(definition.name.source_span()),
                                    format!(
                                        "mathematical definition `{}` is not representable in the mathematical kernel and cannot be exported as a kernel term",
                                        definition.name.as_str(syntax)
                                    ),
                                ));
                            }
                            match kind {
                                eligibility::ContractDefinitionKind::Predicate(result) => {
                                    if let Some(result) = result
                                        && reader.sort(result, IntrinsicDeclaration::Strict)
                                            != Some(Sort::Strict(Level::Constant(0)))
                                    {
                                        return Err(crate::reject(
                                        entry,
                                        crate::SourceOrigin::of(definition.name.source_span()),
                                        "integer predicate requires Strict<0> and cannot be exported as a kernel term"
                                            .to_owned(),
                                    ));
                                    }
                                    if eligibility::is_scalar_integer_predicate(context, definition)
                                    {
                                        crate::side_table_lowering::contracts::check_integer_predicate(
                                        context, entry, definition, body,
                                    )?;
                                    }
                                }
                                eligibility::ContractDefinitionKind::ScalarValue => {}
                            }
                            continue;
                        }
                        let mut domains = Vec::new();
                        let layout = reader
                            .parameters(&mut binders, &mut domains, generics_params)
                            .ok_or_else(|| {
                                Unserved::Type("named implication static parameters")
                                    .at_machine(entry)
                            })?;
                        reader.current_layout = layout.clone();
                        let level_arity = u32::try_from(reader.levels.len()).map_err(|_| {
                            Unserved::Type("named implication level arity").at_machine(entry)
                        })?;
                        domains.extend(reader.domains(&mut binders, parameters).ok_or_else(
                            || {
                                Unserved::Type("named implication parameter domain")
                                    .at_machine(entry)
                            },
                        )?);
                        let result =
                            reader.ty(&mut binders, definition.result).ok_or_else(|| {
                                Unserved::Type("named implication result").at_machine(entry)
                            })?;
                        let proof = if let Some((body, inner)) = body_and_inner {
                            let inner_domains =
                                reader.domains(&mut binders, inner).ok_or_else(|| {
                                    Unserved::Type("named implication arrow domain")
                                        .at_machine(entry)
                                })?;
                            let recursive_definition = inner.is_empty().then_some(symbol);
                            let expected_body = inner.is_empty().then_some(result);
                            let mut proof =
                                reader.term(&binders, body, expected_body, recursive_definition)?;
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
                    let declaration_position = signature.declarations.len();
                    for site in &mut signature.argument_sources.sites[sites_start..] {
                        site.declaration = declaration_position;
                    }
                    (
                        definition.name.as_str(syntax),
                        definition.name.source_span(),
                        layout,
                        level_arity,
                        result,
                        proof,
                        domains,
                    )
                }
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
        let index = u32::try_from(declaration_position)
            .map_err(|_| Unserved::Type("named implication declaration index").at_machine(entry))?;
        let position = definitions
            .binary_search_by_key(&symbol.raw(), |row| row.0.raw())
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
                    name: decl_name.into(),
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
                    name: decl_name.into(),
                    kind: SignatureEntryKind::Assumption {
                        declaration: SymbolHandle::from_parts(symbol.raw(), 1),
                    },
                });
                if let Some(sources) = context.sources {
                    let span = decl_span;
                    let file = sources.get(span.source_id);
                    let logical_path =
                        file.and_then(|source_file| source_file.logical_filename().ok());
                    let content_digest =
                        file.and_then(|source_file| sources.content_digest(source_file.source_id));
                    if let (Some(source_file), Some(module_path), Some(source_content_digest)) =
                        (file, logical_path, content_digest)
                    {
                        assumption_identities.push((
                            index,
                            AssumptionIdentity::Declared {
                                package_identity: source_file.package_identity,
                                module_path: module_path.into_boxed_str(),
                                canonical_name: decl_name.into(),
                                source_content_digest,
                            },
                        ));
                    } else if !selected_exports.is_empty() {
                        return Err(Unserved::Declaration(
                            "mathematical assumption lost its source trust identity",
                        )
                        .at_machine(entry));
                    }
                }
            }
        }
    }
    if !assumption_identities.is_empty() {
        assumption_identities.sort_unstable_by_key(|&(declaration_index, _)| declaration_index);
        signature.assumption_identities = assumption_identities.into_boxed_slice();
    }
    if !selected_exports.is_empty() {
        let mut lowered_exports = Vec::with_capacity(selected_exports.len());
        for selection in selected_exports {
            if selection.symbol.generation() != 1 {
                return Err(Unserved::Declaration(
                    "selected mathematical export carries an invalid symbol handle",
                )
                .at_machine(entry));
            }
            let position = definitions
                .binary_search_by_key(&selection.symbol.arena_index(), |row| row.0.raw())
                .map_err(|_| {
                    Unserved::Declaration(
                        "selected mathematical export was not elaborated into the mathematical signature",
                    )
                    .at_machine(entry)
                })?;
            let Some(elaborated) = definitions[position].1.as_ref() else {
                return Err(Unserved::Declaration(
                    "selected mathematical export was not elaborated into the mathematical signature",
                )
                .at_machine(entry));
            };
            let declaration_index = elaborated.index as usize;
            let Some(declaration) = signature.declarations.get(declaration_index) else {
                return Err(Unserved::Declaration(
                    "selected mathematical export declaration slot is out of range",
                )
                .at_machine(entry));
            };
            if declaration.body.is_none()
                || !matches!(
                    declaration.kind,
                    mathematical_kernel::DeclarationKind::Ordinary
                )
            {
                return Err(Unserved::Declaration(
                    "selected mathematical export must elaborate to a transparent definition",
                )
                .at_machine(entry));
            }
            let matches_entry = signature.entries.get(declaration_index).is_some_and(|row| {
                matches!(
                    row.kind,
                    SignatureEntryKind::Function { machine, .. } if machine == selection.symbol
                )
            });
            if !matches_entry {
                return Err(Unserved::Declaration(
                    "selected mathematical export entry does not match its resolved declaration",
                )
                .at_machine(entry));
            }
            lowered_exports.push(SelectedMathematicalExport {
                symbol: selection.symbol,
                declaration_index,
                package_identity: selection.package_identity,
                module_path: selection.module_path.clone(),
                canonical_name: selection.canonical_name.clone(),
                source_content_digest: selection.source_content_digest,
            });
        }
        signature.selected_exports = lowered_exports.into_boxed_slice();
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
    blocks: &'scope mut Vec<InductiveBlock<'syntax>>,
    pending_block: &'scope mut Option<PendingInductiveBlock>,
    records: &'scope mut Vec<DependentRecord<'syntax>>,
    context: &'scope SideTableContext<'syntax>,
    signature: &'scope mut MathematicalSignature,
    scope: Option<usize>,
    active_mutual: Vec<ActiveMutualEntry>,
    allow_self_field_lookup: bool,
}

impl<'syntax> Reader<'_, 'syntax> {
    pub(super) fn lookup_definition(&self, symbol: SymbolId) -> Option<usize> {
        let position = self
            .definitions
            .binary_search_by_key(&symbol.raw(), |row| row.0.raw())
            .ok()?;
        self.definitions[position].1.as_ref().map(|_| position)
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

    fn state_domains(
        &mut self,
        binders: &mut Vec<Binder<'syntax>>,
        parameters: &[syntax_trees::item::StateParameterHandle],
    ) -> Option<Vec<TermHandle>> {
        let mut domains = Vec::with_capacity(parameters.len());
        for &handle in parameters {
            let parameter = self.context.syntax.items.state_parameter(handle);
            let domain = self.reference_ty(binders, parameter.type_reference)?;
            let binder = self
                .context
                .resolved
                .parameter_symbol(parameter.name.source_span());
            binders.push(Binder {
                symbol: binder,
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
        if is_boolean_symbol(self.context, symbol) {
            return Some(self.signature.arena.insert(Term::Two));
        }
        if self.context.resolved.intrinsic(symbol.raw()) == Some(IntrinsicDeclaration::ProofEmpty) {
            return Some(self.signature.arena.insert(Term::Empty));
        }
        if let Some((owner, ordinal)) = self.context.resolved.variant_owner(symbol) {
            return self
                .named_unit_constructor(binders, None, owner, ordinal as usize)
                .ok();
        }
        self.named_zero_arg_inductive(symbol)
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
        if is_boolean_symbol(self.context, symbol) {
            return Some(self.signature.arena.insert(Term::Two));
        }
        if self
            .definitions
            .binary_search_by_key(&symbol.raw(), |row| row.0.raw())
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
        self.instantiate_inductive_static(binders, symbol, arguments)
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
        if context
            .type_reference_type(reference)
            .is_some_and(|type_id| is_boolean_type_id(context, type_id))
        {
            return Some(self.signature.arena.insert(Term::Two));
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
                let spelling = identifier.as_str(syntax);
                if let Some(term) = self.variable_with_name(binders, symbol, Some(spelling)) {
                    return Some(term);
                }
                self.named_type_or_variable(binders, symbol)
            }
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                lifetime_arguments,
            } if lifetime_arguments.is_empty() => {
                if is_boolean_symbol(context, symbol) {
                    return Some(self.signature.arena.insert(Term::Two));
                }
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
                    .binary_search_by_key(&symbol.raw(), |row| row.0.raw())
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
                self.instantiate_inductive_type_references(binders, symbol, arg_handles)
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

    fn case_two_not(&mut self, scrutinee: TermHandle) -> TermHandle {
        let two = self.signature.arena.insert(Term::Two);
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: two,
            body: two,
        });
        let zero_branch = self.signature.arena.insert(Term::TwoOne);
        let one_branch = self.signature.arena.insert(Term::TwoZero);
        self.signature.arena.insert(Term::CaseTwo {
            motive,
            zero_branch,
            one_branch,
            scrutinee,
        })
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
                if self.allow_self_field_lookup
                    && let ExpressionNode::Name {
                        members,
                        application: None,
                    } = expressions.expression(member.receiver)
                    && let [ident] = expressions.identifier_path_members(*members)
                    && ident.as_str(context.syntax) == "self"
                {
                    let member_name = member.member.as_str(context.syntax);
                    if let Some(distance) = binders.iter().rev().position(|binder| {
                        binder.kind == BinderKind::Parameter
                            && binder.pattern_name == Some(member_name)
                    }) {
                        return Ok(self.signature.arena.insert(Term::Variable(
                            u32::try_from(distance).map_err(|_| {
                                Unserved::Expression("self field binder distance")
                                    .at_machine(self.entry)
                            })?,
                        )));
                    }
                    return Err(Unserved::Expression(
                        "self field is not bound by the current constructor",
                    )
                    .at_machine(self.entry));
                }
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
                if cast.form == language_core::cast_form::CastForm::Value
                    && is_boolean_type_reference(context, cast.target_type)
                    && is_boolean_expression(context, cast.value)
                {
                    let two = self.signature.arena.insert(Term::Two);
                    return self.term(binders, cast.value, Some(two), None);
                }
                self.quotient_projection(binders, cast)
            }
            ExpressionNode::Boolean(value) => {
                Ok(self
                    .signature
                    .arena
                    .insert(if *value { Term::TwoOne } else { Term::TwoZero }))
            }
            ExpressionNode::Unary(unary) => {
                if unary.operator == syntax_trees::expression::UnaryOperator::LogicalNot {
                    let two = self.signature.arena.insert(Term::Two);
                    let operand = self.term(binders, unary.operand, Some(two), None)?;
                    return Ok(self.case_two_not(operand));
                }
                Err(Unserved::Expression("named implication proof term").at_machine(self.entry))
            }
            ExpressionNode::Binary(binary) => {
                let is_boolean_binary = match binary.operator {
                    syntax_trees::expression::BinaryOperator::And
                    | syntax_trees::expression::BinaryOperator::Or => true,
                    syntax_trees::expression::BinaryOperator::Equal
                    | syntax_trees::expression::BinaryOperator::NotEqual => {
                        is_boolean_expression(context, binary.left)
                            && is_boolean_expression(context, binary.right)
                    }
                    _ => false,
                };
                if is_boolean_binary {
                    let two = self.signature.arena.insert(Term::Two);
                    let left = self.term(binders, binary.left, Some(two), None)?;
                    let right = self.term(binders, binary.right, Some(two), None)?;
                    let motive = self.signature.arena.insert(Term::Lambda {
                        domain: two,
                        body: two,
                    });
                    let (zero_branch, one_branch) = if binary.operator
                        == syntax_trees::expression::BinaryOperator::And
                    {
                        (self.signature.arena.insert(Term::TwoZero), right)
                    } else if binary.operator == syntax_trees::expression::BinaryOperator::Or {
                        (right, self.signature.arena.insert(Term::TwoOne))
                    } else if binary.operator == syntax_trees::expression::BinaryOperator::Equal {
                        (self.case_two_not(right), right)
                    } else {
                        (right, self.case_two_not(right))
                    };
                    return Ok(self.signature.arena.insert(Term::CaseTwo {
                        motive,
                        zero_branch,
                        one_branch,
                        scrutinee: left,
                    }));
                }
                Err(Unserved::Expression("named implication proof term").at_machine(self.entry))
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
                if let Some(&(_, math_handle)) = context
                    .resolved
                    .mathematical_definitions
                    .iter()
                    .find(|(candidate, _)| *candidate == symbol)
                {
                    let math_def = context.syntax.root_mathematical_definition(math_handle);
                    if math_definition_has_requires(context.syntax, math_def) {
                        return Err(crate::reject(
                            self.entry,
                            crate::SourceOrigin::of(expressions.source_span(handle)),
                            format!(
                                "mathematical definition `{}` declares `requires` and permits only full application",
                                math_def.name.as_str(context.syntax)
                            ),
                        ));
                    }
                }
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
                                .or_else(|| self.named_zero_arg_inductive(symbol))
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
                    if crate::side_table_lowering::contracts::core_nat_binary_op(context, call)
                        .is_some()
                    {
                        let [left, right] = expressions.expression_handles(call.arguments) else {
                            return Err(Unserved::Expression(
                                "natural arithmetic needs two operands",
                            )
                            .at_machine(self.entry));
                        };
                        let function = static_arguments
                            .is_empty()
                            .then(|| self.natural_function(callee_symbol))
                            .flatten()
                            .ok_or_else(|| {
                                Unserved::Expression("natural arithmetic declaration")
                                    .at_machine(self.entry)
                            })?;
                        let left = self.term(binders, *left, None, None)?;
                        let right = self.term(binders, *right, None, None)?;
                        return Ok(self
                            .signature
                            .arena
                            .apply_arguments(function, &[left, right]));
                    }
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
                    if callee_symbol == self.current_definition
                        || self
                            .active_mutual
                            .iter()
                            .any(|entry| entry.symbol == callee_symbol)
                    {
                        return self.named_recursive_call(
                            binders,
                            callee_symbol,
                            static_arguments,
                            call,
                        );
                    }
                }
                let call_arguments = expressions.expression_handles(call.arguments);
                if let Some(callee_symbol) = direct_callee
                    && let Some(&(_, math_handle)) = context
                        .resolved
                        .mathematical_definitions
                        .iter()
                        .find(|(candidate, _)| *candidate == callee_symbol)
                {
                    let math_def = context.syntax.root_mathematical_definition(math_handle);
                    if math_definition_has_requires(context.syntax, math_def) {
                        let required_arity = context
                            .syntax
                            .items
                            .mathematical_parameters(math_def.parameters)
                            .len();
                        if call_arguments.len() < required_arity {
                            return Err(crate::reject(
                                self.entry,
                                crate::SourceOrigin::of(expressions.source_span(handle)),
                                format!(
                                    "mathematical definition `{}` declares `requires` and permits only full application",
                                    math_def.name.as_str(context.syntax)
                                ),
                            ));
                        }
                        let function = if static_arguments.is_empty() {
                            self.variable_with_name(binders, callee_symbol, None)
                                .ok_or_else(|| {
                                    Unserved::Expression("named implication proof term")
                                        .at_machine(self.entry)
                                })?
                        } else {
                            self.instantiate(binders, callee_symbol, static_arguments)
                                .ok_or_else(|| {
                                    Unserved::Expression("named implication proof term")
                                        .at_machine(self.entry)
                                })?
                        };
                        return self.apply(binders, function, call_arguments);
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
                self.apply(binders, function, call_arguments)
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

fn math_definition_has_requires(
    syntax: &syntax_trees::SyntaxTrees,
    definition: &syntax_trees::item::MathematicalDefinition,
) -> bool {
    syntax
        .items
        .capability_contracts(definition.contracts)
        .iter()
        .any(|contract| {
            matches!(
                contract.kind,
                syntax_trees::item::CapabilityContractKind::Requires
            )
        })
}
