// Resolves local `Build::bind_native` operands and rejoins captured dependency native-binding intents against frozen Product side-tables.

use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::CapturedNativeIntent;
use crate::declaration_selection::ExecutedNativeBinding;
#[cfg(test)]
use crate::declaration_selection::NativeBindingFormation;
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::PackageKeyIdentity;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

use retained_product_selections::CapturedNativeDeclaration;

/// Native binding selection anchored to Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableNativeBindingSelection {
    pub supplier_package: Option<PackageKeyIdentity>,
    pub target: semantic_vocabulary::source_selections::ProductTarget,
    pub resolved: ResolvedRequirement,
    pub locator: semantic_vocabulary::NativeBindingLocator,
    pub source_span: source_text::SourceSpan,
    pub(in super::super) origin: NativeBindingOrigin,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in super::super) enum NativeBindingOrigin {
    Local {
        request: std::sync::Arc<crate::declaration_selection::ProductDeclarationRequest>,
        author: source_text::SourceSpan,
    },
    Captured {
        source: crate::declaration_selection::NativeBindingSource,
        requirement_identity: Box<str>,
        service_declaration: [u8; 32],
    },
}

use prepared_typed_trees_to_lowered_program::side_table_lowering::{
    BoundaryRequirement, BoundaryServiceFact,
};
use source_text::{SourceId, SourceSpan};
use std::sync::Arc;

/// Resolve source spellings only at admission. A captured declaration instead
/// rejoins the exact source instance and method span in the consumer's arena.
type IndexedBoundaryMethod<'syntax> = (
    (&'syntax str, &'syntax str, usize),
    (
        syntax_trees::item::ItemHandle,
        syntax_trees::item::StateSignatureHandle,
        SourceSpan,
    ),
);

type IndexedSpanMethod = (
    (usize, usize, usize),
    (
        syntax_trees::item::ItemHandle,
        syntax_trees::item::StateSignatureHandle,
        SourceSpan,
    ),
);

pub(in super::super) struct BoundaryServices<'syntax> {
    pub(in super::super) syntax: &'syntax SyntaxTrees,
    pub(in super::super) dense: &'syntax DenseSyntaxIndex,
    pub(in super::super) resolved: &'syntax ResolvedSideTable,
    pub(in super::super) files: &'syntax crate::source_inputs::SourceMap,
    callback_conformances:
        std::sync::OnceLock<crate::compile_product::policy::declaration_lookup::RootNameIndex>,
    facts: Vec<Option<Arc<BoundaryServiceFact>>>,
    methods_index: Option<Vec<IndexedBoundaryMethod<'syntax>>>, // Lazily built sorted `(owner, method, source_id)` table for O(log N) `named()` lookup.
    methods_by_span: Option<Box<[IndexedSpanMethod]>>, // Lazily built sorted `(source_id, start, end)` table for O(log N) captured requirement lookup.
}

impl<'syntax> BoundaryServices<'syntax> {
    pub(in super::super) fn new(
        syntax: &'syntax SyntaxTrees,
        dense: &'syntax DenseSyntaxIndex,
        resolved: &'syntax ResolvedSideTable,
        files: &'syntax crate::source_inputs::SourceMap,
    ) -> Self {
        Self {
            syntax,
            dense,
            resolved,
            files,
            callback_conformances: std::sync::OnceLock::new(),
            facts: Vec::new(),
            methods_index: None,
            methods_by_span: None,
        }
    }

    fn ensure_methods_by_span(&mut self) {
        if self.methods_by_span.is_some() {
            return;
        }
        let syntax = self.syntax;
        let mut entries = Vec::new();
        for &handle in syntax.root_item_handles() {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                continue;
            };
            let source = definition.name.source_span().source_id;
            if !definition.is_boundary || !self.selected_product_source(None, source) {
                continue;
            }
            for &signature in syntax.items.state_signatures(definition.machines) {
                let method = syntax.items.state_signature(signature);
                let span = method.name.source_span();
                if span.source_id != source {
                    continue;
                }
                entries.push((
                    (source.0, span.span.start, span.span.end),
                    (handle, signature, span),
                ));
            }
        }
        entries.sort_unstable_by_key(|&(key, _)| key);
        self.methods_by_span = Some(entries.into_boxed_slice());
    }

    pub(in super::super) fn resolve_by_span(
        &mut self,
        source_id: SourceId,
        span: source_text::Span,
    ) -> Result<ResolvedRequirement, &'static str> {
        self.ensure_methods_by_span();
        let entries = self
            .methods_by_span
            .as_deref()
            .expect("boundary span index initialized");
        let target_key = (source_id.0, span.start, span.end);
        let start = entries.partition_point(|&(key, _)| key < target_key);
        let mut found = None;
        for &(key, (handle, signature, method_span)) in &entries[start..] {
            if key != target_key {
                break;
            }
            let owner = self
                .resolved
                .item_symbol(self.dense, handle)
                .ok_or("unresolved boundary trait")?;
            let Item::Trait(definition) = self.syntax.root_item(handle) else {
                return Err("missing boundary requirement");
            };
            if found
                .replace((
                    BoundaryRequirement { owner, signature },
                    method_span,
                    definition,
                ))
                .is_some()
            {
                return Err("ambiguous boundary requirement");
            }
        }
        let (requirement, method_span, definition) = found.ok_or("missing boundary requirement")?;
        self.finish_resolved_requirement(requirement, method_span, definition)
    }

    fn ensure_methods_index(&mut self) {
        if self.methods_index.is_some() {
            return;
        }
        let syntax = self.syntax;
        let mut entries = Vec::new();
        for &handle in syntax.root_item_handles() {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                continue;
            };
            let source = definition.name.source_span().source_id;
            if !definition.is_boundary || !self.selected_product_source(None, source) {
                continue;
            }
            let owner_name = definition.name.as_str(syntax);
            for &signature in syntax.items.state_signatures(definition.machines) {
                let method = syntax.items.state_signature(signature);
                let span = method.name.source_span();
                if span.source_id != source {
                    continue;
                }
                entries.push((
                    (owner_name, method.name.as_str(syntax), source.0),
                    (handle, signature, span),
                ));
            }
        }
        entries.sort_unstable_by_key(|&(key, _)| key);
        self.methods_index = Some(entries);
    }

    pub(in super::super) fn named(
        &mut self,
        target: Option<SourceId>,
        path: &str,
    ) -> Result<ResolvedRequirement, &'static str> {
        let semantic_vocabulary::RequirementName {
            owner,
            method: member,
        } = semantic_vocabulary::RequirementName::parse(path)
            .ok_or("expected a boundary requirement")?;
        self.ensure_methods_index();
        let entries = self
            .methods_index
            .as_deref()
            .expect("boundary method index initialized");
        let mut found = None;
        if let Some(expected_source) = target {
            let target_key = (owner, member, expected_source.0);
            let start = entries.partition_point(|&(key, _)| key < target_key);
            for &(key, (handle, signature, span)) in &entries[start..] {
                if key != target_key {
                    break;
                }
                let owner_symbol = self
                    .resolved
                    .item_symbol(self.dense, handle)
                    .ok_or("unresolved boundary trait")?;
                let Item::Trait(definition) = self.syntax.root_item(handle) else {
                    return Err("missing boundary requirement");
                };
                if found
                    .replace((
                        BoundaryRequirement {
                            owner: owner_symbol,
                            signature,
                        },
                        span,
                        definition,
                    ))
                    .is_some()
                {
                    return Err("ambiguous boundary requirement");
                }
            }
        } else {
            let start = entries.partition_point(|&((candidate_owner, candidate_member, _), _)| {
                (candidate_owner, candidate_member) < (owner, member)
            });
            for &((candidate_owner, candidate_member, _), (handle, signature, span)) in
                &entries[start..]
            {
                if candidate_owner != owner || candidate_member != member {
                    break;
                }
                let owner_symbol = self
                    .resolved
                    .item_symbol(self.dense, handle)
                    .ok_or("unresolved boundary trait")?;
                let Item::Trait(definition) = self.syntax.root_item(handle) else {
                    return Err("missing boundary requirement");
                };
                if found
                    .replace((
                        BoundaryRequirement {
                            owner: owner_symbol,
                            signature,
                        },
                        span,
                        definition,
                    ))
                    .is_some()
                {
                    return Err("ambiguous boundary requirement");
                }
            }
        }
        let (requirement, span, definition) = found.ok_or("missing boundary requirement")?;
        self.finish_resolved_requirement(requirement, span, definition)
    }

    fn operand(
        &mut self,
        operand: &crate::declaration_selection::ProductDeclarationOperand,
    ) -> Result<ResolvedRequirement, &'static str> {
        let names = crate::compile_product::ProductNames {
            sources: self.files,
            resolved: self.resolved,
        };
        let (target, path) = names.resolve(operand.source_span.source_id, &operand.path)?;
        let mut resolved = self.named(target, path)?;
        if let Some(graph) = &operand.application {
            self.apply_arguments(&mut resolved, graph, operand.source_span.source_id)?;
        }
        Ok(resolved)
    }

    /// A callback argument denotes the selected member, independent of the
    /// alias used to import its file or the occurrence of the Build call.
    pub(in super::super) fn apply_arguments(
        &self,
        resolved: &mut ResolvedRequirement,
        graph: &crate::declaration_selection::product_operands::ProductStaticOperandGraph,
        author: SourceId,
    ) -> Result<(), &'static str> {
        self.apply_arguments_with_anchors(resolved, graph, author, |_, _| {})
    }

    /// Like [`Self::apply_arguments`], but also reports each resolved callback
    /// operand handle together with its canonical member declaration span so
    /// retained applications can anchor callback source files.
    pub(in super::super) fn apply_arguments_with_anchors(
        &self,
        resolved: &mut ResolvedRequirement,
        graph: &crate::declaration_selection::product_operands::ProductStaticOperandGraph,
        author: SourceId,
        mut on_callback_anchor: impl FnMut(
            arena::Handle<crate::declaration_selection::product_operands::ProductStaticOperand>,
            SourceSpan,
        ),
    ) -> Result<(), &'static str> {
        let invalid = "invalid static native requirement application";
        let root = graph.operands.try_get(graph.root).ok_or(invalid)?;
        let application = graph
            .applications
            .try_get(root.application)
            .ok_or(invalid)?;
        let arguments = graph
            .static_arguments
            .span(application.arguments)
            .ok_or(invalid)?;
        let signature = self
            .syntax
            .items
            .state_signature(resolved.requirement.signature);
        if arguments.is_empty()
            || arguments.len() != signature.type_parameters.len()
            || !application.lifetimes.is_empty()
            || application.member.is_valid()
        {
            return Err(invalid);
        }
        let names = crate::compile_product::ProductNames {
            sources: self.files,
            resolved: self.resolved,
        };
        let mut identities = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            let operand = graph.operands.try_get(argument).ok_or(invalid)?;
            if operand.application.is_valid() {
                return Err(invalid);
            }
            if let Some(integer) = &operand.integer {
                let value = integer.decimal_value_i128().ok_or(invalid)?;
                let atom = format!("index-expression(integer({value}))");
                resolved
                    .applied_operands
                    .push(AppliedRequirementOperand::Const(bignum::BigInt::from_i128(
                        value,
                    )));
                identities.push(atom);
                continue;
            }
            if operand.structural_type.is_valid()
                && let Some(
                    crate::declaration_selection::product_operands::ProductOperandType::CanonicalConst(
                        const_value,
                    ),
                ) = graph.types.try_get(operand.structural_type)
            {
                let decoded = const_value.decode_encoding().ok_or(invalid)?;
                let application_identity::const_value::DecodedCanonicalConstValue::Integer {
                    value,
                    ..
                } = decoded
                else {
                    return Err(invalid);
                };
                let atom = format!("index-expression(integer({value}))");
                resolved
                    .applied_operands
                    .push(AppliedRequirementOperand::Const(value));
                identities.push(atom);
                continue;
            }
            let path = graph
                .names
                .span(operand.path)
                .ok_or(invalid)?
                .iter()
                .map(|name| name.text.as_ref())
                .collect::<Vec<_>>()
                .join("::");
            let (target, path) = names.resolve(author, &path)?;
            let declaration = self.callback_member(target, path)?;
            on_callback_anchor(argument, declaration);
            let file = self.files.get(declaration.source_id).ok_or(invalid)?;
            let filename = file.logical_filename().map_err(|_| invalid)?;
            resolved.arguments.push(declaration);
            resolved
                .applied_operands
                .push(AppliedRequirementOperand::Callback(declaration));
            let qualified = format!("{filename}::{path}");
            identities.push(match file.package_identity {
                Some(package) => application_identity::type_identity::package_declaration_identity(
                    package, &qualified,
                ),
                None => qualified,
            });
        }
        resolved.applied_identity =
            Some(format!("{}<{}>", resolved.identity(), identities.join(", ")).into_boxed_str());
        Ok(())
    }

    pub(in super::super) fn apply_captured_arguments(
        &self,
        resolved: &mut ResolvedRequirement,
        graph: &crate::declaration_selection::product_operands::ProductStaticOperandGraph,
        supplier_package: Option<PackageKeyIdentity>,
    ) -> Result<(), &'static str> {
        let invalid = "invalid captured static native requirement application";
        let root = graph.operands.try_get(graph.root).ok_or(invalid)?;
        if !root.application.is_valid() {
            return Ok(());
        }
        let application = graph
            .applications
            .try_get(root.application)
            .ok_or(invalid)?;
        let arguments = graph
            .static_arguments
            .span(application.arguments)
            .ok_or(invalid)?;
        let signature = self
            .syntax
            .items
            .state_signature(resolved.requirement.signature);
        if arguments.is_empty()
            || arguments.len() != signature.type_parameters.len()
            || !application.lifetimes.is_empty()
            || application.member.is_valid()
        {
            return Err(invalid);
        }
        for &argument in arguments {
            let operand = graph.operands.try_get(argument).ok_or(invalid)?;
            if operand.application.is_valid() {
                return Err(invalid);
            }
            if let Some(integer) = &operand.integer {
                let value = integer.decimal_value_i128().ok_or(invalid)?;
                resolved
                    .applied_operands
                    .push(AppliedRequirementOperand::Const(bignum::BigInt::from_i128(
                        value,
                    )));
                continue;
            }
            if operand.structural_type.is_valid()
                && let Some(
                    crate::declaration_selection::product_operands::ProductOperandType::CanonicalConst(
                        const_value,
                    ),
                ) = graph.types.try_get(operand.structural_type)
            {
                let decoded = const_value.decode_encoding().ok_or(invalid)?;
                let application_identity::const_value::DecodedCanonicalConstValue::Integer {
                    value,
                    ..
                } = decoded
                else {
                    return Err(invalid);
                };
                resolved
                    .applied_operands
                    .push(AppliedRequirementOperand::Const(value));
                continue;
            }
            let names = graph.names.span(operand.path).ok_or(invalid)?;
            let declaration = operand
                .declaration
                .or_else(|| names.last().and_then(|name| name.declaration));
            let declaration = match declaration {
                Some(span) => span,
                None => {
                    let joined = names
                        .iter()
                        .map(|name| name.text.as_ref())
                        .collect::<Vec<_>>()
                        .join("::");
                    let stripped = if let Some(rest) = joined.strip_prefix('|')
                        && let Some((_, after)) = rest.split_once("|::")
                    {
                        after
                    } else {
                        joined.as_str()
                    };
                    self.callback_member_in_package(supplier_package, stripped)?
                }
            };
            resolved.arguments.push(declaration);
            resolved
                .applied_operands
                .push(AppliedRequirementOperand::Callback(declaration));
        }
        Ok(())
    }

    fn callback_conformances(
        &self,
    ) -> &crate::compile_product::policy::declaration_lookup::RootNameIndex {
        self.callback_conformances.get_or_init(|| {
            let mut index =
                crate::compile_product::policy::declaration_lookup::RootNameIndex::new();
            for &handle in self.syntax.root_item_handles() {
                let Item::Conformance(implementation) = self.syntax.root_item(handle) else {
                    continue;
                };
                let Some(alias) = &implementation.alias else {
                    continue;
                };
                if self.selected_product_source(None, alias.source_span().source_id) {
                    index.insert(alias.as_str(self.syntax), handle);
                }
            }
            index
        })
    }

    fn callback_member_in_package(
        &self,
        package: Option<PackageKeyIdentity>,
        path: &str,
    ) -> Result<SourceSpan, &'static str> {
        use syntax_trees::item::ConformanceMember;
        let callback =
            semantic_vocabulary::RequirementName::parse(path).ok_or("invalid callback path")?;
        let mut found = None;
        for handle in self.callback_conformances().iter_named(callback.owner) {
            let Item::Conformance(implementation) = self.syntax.root_item(handle) else {
                continue;
            };
            let Some(alias) = &implementation.alias else {
                continue;
            };
            let source_id = alias.source_span().source_id;
            let package_matches = package.is_none_or(|expected| {
                self.files
                    .get(source_id)
                    .is_some_and(|file| file.package_identity == Some(expected))
            });
            if alias.as_str(self.syntax) != callback.owner || !package_matches {
                continue;
            }
            for member in self
                .syntax
                .items
                .conformance_members(implementation.members)
            {
                if let ConformanceMember::Machine(machine) = member
                    && machine.name.as_str(self.syntax) == callback.method
                    && found.replace(machine.name.source_span()).is_some()
                {
                    return Err("ambiguous native callback");
                }
            }
        }
        found.ok_or("missing native callback")
    }

    fn callback_member(
        &self,
        target: Option<SourceId>,
        path: &str,
    ) -> Result<SourceSpan, &'static str> {
        use syntax_trees::item::ConformanceMember;
        let callback =
            semantic_vocabulary::RequirementName::parse(path).ok_or("invalid callback path")?;
        let mut found = None;
        for handle in self.callback_conformances().iter_named(callback.owner) {
            let Item::Conformance(implementation) = self.syntax.root_item(handle) else {
                continue;
            };
            let Some(alias) = &implementation.alias else {
                continue;
            };
            if alias.as_str(self.syntax) != callback.owner
                || target.is_some_and(|expected| expected != alias.source_span().source_id)
            {
                continue;
            }
            for member in self
                .syntax
                .items
                .conformance_members(implementation.members)
            {
                if let ConformanceMember::Machine(machine) = member
                    && machine.name.as_str(self.syntax) == callback.method
                    && found.replace(machine.name.source_span()).is_some()
                {
                    return Err("ambiguous native callback");
                }
            }
        }
        found.ok_or("missing native callback")
    }

    fn selected_product_source(&self, target: Option<SourceId>, source: SourceId) -> bool {
        target.is_none_or(|expected| expected == source)
            && self.files.source_is_selected(source)
            && self.files.get(source).is_some_and(|file| {
                file.dependency_scope == source_provenance::DependencyScope::Product
            })
    }

    fn finish_resolved_requirement(
        &mut self,
        requirement: BoundaryRequirement,
        span: SourceSpan,
        definition: &syntax_trees::item::TraitDefinition,
    ) -> Result<ResolvedRequirement, &'static str> {
        let syntax = self.syntax;
        let index = requirement.owner.zero_based_index();
        if self.facts.len() <= index {
            self.facts.resize_with(index + 1, || None);
        }
        let fact = &mut self.facts[index];
        if fact.is_none() {
            *fact = Some(Arc::new(BoundaryServiceFact::new(
                syntax,
                self.dense,
                self.resolved,
                self.files,
                requirement.owner,
                definition,
            )?));
        }
        let service = fact.as_ref().ok_or("missing boundary service")?.clone();
        service
            .method(requirement)
            .ok_or("missing boundary method")?;
        let member = self
            .resolved
            .boundary_member(requirement.signature)
            .ok_or("missing boundary member symbol")?;
        let signature_declaration = syntax.items.state_signature(requirement.signature);
        let is_generic = !definition.type_parameters.is_empty()
            || !signature_declaration.type_parameters.is_empty();
        let has_default_body = signature_declaration.default_body.is_some();
        Ok(ResolvedRequirement {
            arguments: Vec::new(),
            applied_operands: Vec::new(),
            applied_identity: None,
            requirement,
            member,
            is_generic,
            has_default_body,
            span,
            service,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AppliedRequirementOperand {
    Const(bignum::BigInt),
    Callback(SourceSpan),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedRequirement {
    arguments: Vec<SourceSpan>, // Canonical callback declaration spans; compared on duplicate-binding checks regardless of import alias.
    pub applied_operands: Vec<AppliedRequirementOperand>, // Ordered static arguments applied to a generic native requirement.
    applied_identity: Option<Box<str>>, // Populated only when static callback arguments were applied.
    pub requirement: BoundaryRequirement,
    pub member: symbol_resolved_trees::side_table::SymbolId,
    pub is_generic: bool,
    pub has_default_body: bool,
    pub span: SourceSpan,
    pub service: Arc<BoundaryServiceFact>,
}

impl ResolvedRequirement {
    pub fn identity(&self) -> &str {
        if let Some(identity) = &self.applied_identity {
            return identity;
        }
        self.service
            .identity(self.requirement)
            .expect("admitted boundary method")
    }
}

/// Admits executed `Build::bind_native` requests over frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
pub(in super::super) fn collect_native_bindings_from_side_tables(
    services: &mut BoundaryServices<'_>,
    supplier_package: Option<PackageKeyIdentity>,
    executed: &[ExecutedNativeBinding],
) -> Result<Vec<SideTableNativeBindingSelection>, Vec<Diagnostic>> {
    let mut selections = Vec::with_capacity(executed.len());
    for event in executed {
        let request = event.request.as_ref();
        request.validate_shape().map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(request.source_span),
            ]
        })?;
        if request.operation != BuildOperation::NativeBinding {
            return Err(vec![
                Diagnostic::error("native binding has the wrong designated operation")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(request.source_span),
            ]);
        }
        let [operand] = request.operands.as_ref() else {
            return Err(vec![
                Diagnostic::error("native binding lost its exact requirement operand")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(request.source_span),
            ]);
        };
        let Ok(resolved) = services.operand(operand) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "Product requirement `{}` does not name one visible declaration",
                    operand.path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(operand.source_span),
            ]);
        };
        if resolved.has_default_body {
            return Err(vec![
                Diagnostic::error(format!(
                    "native binding for `{}` cannot target a machine default or native-callback requirement",
                    operand.path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(request.source_span),
            ]);
        }
        if selections
            .iter()
            .any(|existing: &SideTableNativeBindingSelection| {
                existing.target == event.target
                    && existing.resolved.requirement == resolved.requirement
                    && existing.resolved.arguments == resolved.arguments
                    && existing.resolved.applied_operands == resolved.applied_operands
            })
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "conflicting native bindings for the same requirement, target and supplier precedence (`{}` on `{}`)",
                    operand.path,
                    event.target.canonical_name()
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingConflict)
                .with_source_span(request.source_span),
            ]);
        }
        selections.push(SideTableNativeBindingSelection {
            supplier_package,
            target: event.target,
            resolved,
            locator: event.locator.clone(),
            source_span: request.source_span,
            origin: NativeBindingOrigin::Local {
                request: std::sync::Arc::clone(&event.request),
                author: event.selecting_machine,
            },
        });
    }
    Ok(selections)
}

/// Rejoins captured dependency native binding intents over frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
#[cfg_attr(not(test), allow(dead_code))]
pub(in super::super) fn collect_captured_from_side_tables(
    services: &mut BoundaryServices<'_>,
    declarations: &[CapturedNativeDeclaration],
    intents: &[CapturedNativeIntent],
) -> Result<Vec<SideTableNativeBindingSelection>, Vec<Diagnostic>> {
    let receiving_index =
        crate::compile_product::retained_application::ReceivingFileIndex::new(services.files);
    collect_captured_from_side_tables_with_index(services, &receiving_index, declarations, intents)
}

pub(in super::super) fn collect_captured_from_side_tables_with_index(
    services: &mut BoundaryServices<'_>,
    receiving_index: &crate::compile_product::retained_application::ReceivingFileIndex<'_>,
    declarations: &[CapturedNativeDeclaration],
    intents: &[CapturedNativeIntent],
) -> Result<Vec<SideTableNativeBindingSelection>, Vec<Diagnostic>> {
    let mut selections = Vec::with_capacity(intents.len());
    for intent in intents {
        let Some(captured) = declarations.get(intent.declaration as usize) else {
            return Err(vec![
                Diagnostic::error(
                    "captured native binding intent references a missing declaration",
                )
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]);
        };
        let invalid = |reason: &str| {
            vec![
                Diagnostic::error(format!(
                    "captured native binding `{}`: {reason}",
                    captured.requirement_identity
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]
        };
        let instance =
            match receiving_index.find_product_continuation(captured.requirement.source()) {
                Ok(Some(instance)) => instance,
                Ok(None) => continue,
                Err(()) => return Err(invalid("expected one admitted requirement source")),
            };
        if captured.requirement.kind() != symbols::SymbolKind::State {
            return Err(invalid("expected one admitted requirement source"));
        }
        let mut resolved = services
            .resolve_by_span(instance.source_id, captured.requirement.span())
            .map_err(invalid)?;
        let identity = if let Some(application) = &captured.application {
            let reanchored = crate::compile_product::retained_application::reanchor_retained_application_with_index(
                application,
                receiving_index,
                &captured.source.requirement_path,
                source_provenance::DependencyScope::Product,
            ).map_err(|diagnostic| vec![diagnostic])?;
            services
                .apply_captured_arguments(&mut resolved, &reanchored, instance.package_identity)
                .map_err(invalid)?;
            application.identity.as_ref()
        } else {
            resolved.identity()
        };
        if captured.requirement_identity.as_ref() != identity
            || captured.service_declaration != resolved.service.commitment()
        {
            return Err(invalid(
                "requirement identity or service commitment changed",
            ));
        }
        selections.push(SideTableNativeBindingSelection {
            supplier_package: Some(captured.source.producer.package),
            target: intent.target,
            resolved,
            locator: intent.locator.clone(),
            source_span: source_text::SourceSpan::default(),
            origin: NativeBindingOrigin::Captured {
                source: captured.source.clone(),
                requirement_identity: captured.requirement_identity.clone(),
                service_declaration: captured.service_declaration,
            },
        });
    }
    Ok(selections)
}

/// Captured native binding declaration anchored to a Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg(test)]
pub struct SideTableCapturedNativeDeclaration {
    pub package: PackageKeyIdentity,
    pub requirement: BoundaryRequirement,
    pub service_commitment: [u8; 32],
    pub source_span: source_text::SourceSpan,
}

/// Validates native binding formations and executed selections over frozen
/// `SyntaxTrees`, `ResolvedSideTable`, and `SourceMap`.
#[cfg(test)]
pub fn capture_package_intents_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    package: PackageKeyIdentity,
    formations: &[NativeBindingFormation],
    executed: &[ExecutedNativeBinding],
) -> Result<
    (
        Vec<SideTableCapturedNativeDeclaration>,
        Vec<SideTableNativeBindingSelection>,
    ),
    Vec<Diagnostic>,
> {
    if formations.is_empty() && executed.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut services = BoundaryServices::new(syntax, dense_index, resolved, sources);
    let mut declarations = Vec::with_capacity(formations.len());
    for formation in formations {
        formation.seal(package).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]
        })?;
        let [operand] = formation.request.operands.as_ref() else {
            return Err(vec![
                Diagnostic::error("expected one native requirement")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]);
        };
        let resolved = services.operand(operand).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(formation.request.source_span),
            ]
        })?;
        declarations.push(SideTableCapturedNativeDeclaration {
            package,
            requirement: resolved.requirement,
            service_commitment: resolved.service.commitment(),
            source_span: formation.request.source_span,
        });
    }
    let intents = collect_native_bindings_from_side_tables(&mut services, Some(package), executed)?;
    Ok((declarations, intents))
}

#[cfg(test)]
mod side_table_commitment_tests {
    use super::*;
    use crate::source_inputs::SourceMap;
    use std::path::Path;
    use std::sync::Arc;

    #[test]
    fn native_bindings_distinguish_callbacks_but_reject_an_alias_of_the_same_callback() {
        use crate::declaration_selection::product_operands::{
            ProductOperandName, ProductStaticApplication, ProductStaticOperand,
            ProductStaticOperandGraph,
        };
        use crate::declaration_selection::{ProductDeclarationOperand, ProductDeclarationRequest};
        use semantic_vocabulary::source_selections::ProductTarget;
        let mut files = SourceMap::default();
        let mut add = |path: &str, text: &str| {
            files
                .add_checked_instance(
                    Path::new("pkg").join(path),
                    text,
                    "pkg".into(),
                    PackageKeyIdentity::from_digest([4; 32]),
                    source_admission::SourceOrigin::User,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Product,
                )
                .source_id
        };
        let author = add("build.omg", "machine build() {}");
        let source = add(
            "workers.omg",
            "
            public boundary trait Entry { machine run() reaches none; }
            public Pool satisfies Entry { machine run() {} }
            public Task satisfies Entry { machine run() {} }
            public boundary trait Host { machine start<const Worker: Entry::run>() reaches none; }",
        );
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![author, source], vec![])
                .unwrap();
        let mut request = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(
            parsed.syntax.into_trees(),
        );
        request.sources = Some(Arc::new(files.clone()));
        request.top_level_bindings = ["workers", "also"]
            .map(|alias| {
                crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                    author, source, alias,
                )
            })
            .to_vec();
        let indexed = syntax_trees_to_symbol_resolved_trees::index_product_declarations(request);
        assert!(indexed.is_ok());
        let mut services = BoundaryServices::new(
            &indexed.ast,
            &indexed.dense_index,
            &indexed.side_table,
            &files,
        );
        let binding = |callback: &str, offset| {
            let source_span = SourceSpan::new(author, source_text::Span::new(offset, offset + 1));
            let mut graph = ProductStaticOperandGraph::default();
            let name = |text: &str| ProductOperandName {
                text: text.into(),
                source_span,
                ..Default::default()
            };
            let callback = graph.operands.insert(ProductStaticOperand {
                path: graph.names.insert_many([name(callback), name("run")]),
                ..Default::default()
            });
            let application = graph.applications.insert(ProductStaticApplication {
                arguments: graph.static_arguments.insert_many([callback]),
                ..Default::default()
            });
            graph.root = graph.operands.insert(ProductStaticOperand {
                path: graph
                    .names
                    .insert_many([name("|workers|::Host"), name("start")]),
                application,
                ..Default::default()
            });
            ExecutedNativeBinding {
                request: Arc::new(ProductDeclarationRequest {
                    operation: BuildOperation::NativeBinding,
                    source_span,
                    operands: std::sync::Arc::from([ProductDeclarationOperand {
                        path: "|workers|::Host::start".into(),
                        source_span,
                        application: Some(Arc::new(graph)),
                    }]),
                }),
                target: ProductTarget::WindowsX86_64,
                selecting_machine: source_span,
                locator: semantic_vocabulary::NativeBindingLocator::Syscall { number: 1 },
            }
        };
        let pool = binding("|workers|::Pool", 1);
        let task = binding("|workers|::Task", 2);
        let selected =
            collect_native_bindings_from_side_tables(&mut services, None, &[pool.clone(), task])
                .unwrap();
        assert_ne!(
            selected[0].resolved.identity(),
            selected[1].resolved.identity()
        );
        let duplicate = binding("|also|::Pool", 3);
        let mut other_target = duplicate.clone();
        other_target.target = ProductTarget::WindowsArm64;
        collect_native_bindings_from_side_tables(
            &mut services,
            None,
            &[pool.clone(), other_target],
        )
        .unwrap();
        assert!(
            collect_native_bindings_from_side_tables(
                &mut services,
                None,
                &[binding("|workers|::Absent", 4)]
            )
            .is_err()
        );
        let errors =
            collect_native_bindings_from_side_tables(&mut services, None, &[pool, duplicate])
                .unwrap_err();
        assert_eq!(
            errors[0].refusal_kind,
            Some(DriverRefusalKind::NativeBindingConflict.into())
        );
    }

    #[test]
    fn captured_binding_rejoins_only_the_aliased_package_and_exact_method() {
        use crate::declaration_selection::{NativeBindingSource, ProductDeclarationOperand};
        use semantic_vocabulary::source_selections::{NativeBindingProducer, ProductTarget};
        let mut files = SourceMap::default();
        let mut add = |root: &str, digest| {
            files.add_checked_instance(
            Path::new(root).join("clock.omg"),
            "public boundary trait Clock { machine now() -> u64 reaches none; machine after() reaches none; }",
            root.into(), PackageKeyIdentity::from_digest([digest;32]), source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base, source_provenance::DependencyScope::Product,
        ).source_id
        };
        let first = add("first", 1);
        let second = add("second", 2);
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![first, second], vec![])
                .unwrap();
        let mut request = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(
            parsed.syntax.into_trees(),
        );
        request.sources = Some(Arc::new(files.clone()));
        request.top_level_bindings = vec![
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(first, second, "other"),
        ];
        let indexed = syntax_trees_to_symbol_resolved_trees::index_product_declarations(request);
        assert!(indexed.is_ok());
        let mut services = BoundaryServices::new(
            &indexed.ast,
            &indexed.dense_index,
            &indexed.side_table,
            &files,
        );
        let operand = ProductDeclarationOperand {
            path: "|other|::Clock::now".into(),
            application: None,
            source_span: SourceSpan::new(first, source_text::Span::new(0, 1)),
        };
        let selected = services.operand(&operand).unwrap();
        assert_eq!(selected.span.source_id, second);
        let missing = ProductDeclarationOperand {
            path: "|missing|::Clock::now".into(),
            ..operand.clone()
        };
        assert!(services.operand(&missing).is_err());
        assert!(services.named(None, "Clock::now").is_err());
        let collision = services.named(Some(first), "Clock::now").unwrap();
        assert_ne!(selected.requirement.owner, collision.requirement.owner);
        let other_method = services.named(Some(second), "Clock::after").unwrap();
        assert_ne!(selected.requirement, other_method.requirement);
        assert!(Arc::ptr_eq(&selected.service, &other_method.service));
        let declaration = CapturedNativeDeclaration {
            source: NativeBindingSource {
                producer: NativeBindingProducer {
                    package: files.get(second).unwrap().package_identity.unwrap(),
                    declaration_path: "build".into(),
                    callable_identity: "build(@mutable Build)".into(),
                },
                requirement_path: operand.path,
                source_occurrence_digest: [3; 32],
                resolution_stratum: source_admission::SourceResolutionStratum::Base,
            },
            requirement: source_admission::RetainedDeclaration::from_retained_parts(
                files.get(second).unwrap().clone(),
                selected.span.span,
                symbols::SymbolKind::State,
            )
            .unwrap(),
            requirement_identity: Box::from(selected.identity()),
            service_declaration: selected.service.commitment(),
            application: None,
            dependency_alias: None,
        };
        let intents = [CapturedNativeIntent {
            declaration: 0,
            target: ProductTarget::LinuxX86_64,
            locator: semantic_vocabulary::NativeBindingLocator::Syscall { number: 1 },
        }];
        let bindings = collect_captured_from_side_tables(
            &mut services,
            std::slice::from_ref(&declaration),
            &intents,
        )
        .unwrap();
        assert_eq!(bindings[0].resolved.requirement, selected.requirement);
        let lowered = [super::super::super::LoweredRequirement {
            constants: Vec::new(),
            callbacks: Vec::new(),
            service: semantic_vocabulary::ServiceId::new(1).unwrap(),
            requirement: collision.requirement,
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
        }];
        assert_eq!(
            super::super::super::lowered_boundary(&lowered, bindings[0].resolved.requirement)
                .unwrap(),
            None
        );
        let mut changed = declaration;
        changed.service_declaration[0] ^= 1;
        assert!(collect_captured_from_side_tables(&mut services, &[changed], &intents).is_err());
    }

    #[test]
    fn side_table_service_commitments_and_package_intents_validate_and_fail_closed() {
        let mut files = SourceMap::default();
        let package = PackageKeyIdentity::from_digest([0x31; 32]).unwrap();
        let source = "public boundary trait Clock { machine now() -> u64 reaches Clock; }
public machine main() -> u64 { 0u64 }";
        let source_id = files
            .add_checked_instance(
                Path::new("pkg/main.omg").to_path_buf(),
                source,
                "pkg".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![source_id], vec![])
                .unwrap();
        let syntax = parsed.syntax.into_trees();
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        let mut services = BoundaryServices::new(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
        );
        let first = services.named(None, "Clock::now").unwrap();
        let second = services.named(None, "Clock::now").unwrap();
        assert!(Arc::ptr_eq(&first.service, &second.service));
        assert_ne!(first.service.commitment(), [0; 32]);
        assert!(services.named(None, "main::now").is_err());
        assert!(services.named(None, "foreign::Clock::now").is_err());

        // Empty formations + executed intents succeed cleanly.
        let (declarations, intents) = capture_package_intents_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            package,
            &[],
            &[],
        )
        .expect("empty intents capture succeeds");
        assert!(declarations.is_empty() && intents.is_empty());
    }

    #[test]
    fn captured_native_callback_anchors_separate_implementation_source() {
        use crate::declaration_selection::product_operands::{
            ProductOperandName, ProductStaticApplication, ProductStaticOperand,
            ProductStaticOperandGraph,
        };

        let mut files = SourceMap::default();
        let package = PackageKeyIdentity::from_digest([0x42; 32]).unwrap();
        let io_source = files
            .add_checked_instance(
                Path::new("sys/thread/thread_io.omg").to_path_buf(),
                "public boundary trait WorkerEntry { machine run() -> u64 reaches none; }\n\
                 public boundary trait ThreadIo { machine spawn<const Entry: WorkerEntry::run>() -> u64 reaches ThreadIo; }\n",
                "sys".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let impl_source = files
            .add_checked_instance(
                Path::new("sys/thread/thread.omg").to_path_buf(),
                "use thread/thread_io.omg as io;\n\
                 public WorkerImpl satisfies |io|::WorkerEntry { machine run() -> u64 reaches none { 0u64 } }\n",
                "sys".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let bindings_source = files
            .add_checked_instance(
                Path::new("sys/thread/bindings.omg").to_path_buf(),
                "use thread/thread_io.omg as io;\n\
                 use thread/thread.omg as impl_mod;\n",
                "sys".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed = crate::ParsedStageSources::parse(
            Arc::new(files.clone()),
            vec![io_source, impl_source, bindings_source],
            vec![],
        )
        .unwrap();
        let mut request = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(
            parsed.syntax.into_trees(),
        );
        request.sources = Some(Arc::new(files.clone()));
        request.top_level_bindings = vec![
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                impl_source,
                io_source,
                "io",
            ),
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                bindings_source,
                io_source,
                "io",
            ),
            crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                bindings_source,
                impl_source,
                "impl_mod",
            ),
        ];
        let indexed = syntax_trees_to_symbol_resolved_trees::index_product_declarations(request);
        assert!(indexed.is_ok());

        let mut services = BoundaryServices::new(
            &indexed.ast,
            &indexed.dense_index,
            &indexed.side_table,
            &files,
        );
        let mut selected = services.named(Some(io_source), "ThreadIo::spawn").unwrap();

        let mut graph = ProductStaticOperandGraph::default();
        let argument_path = graph.names.insert_many([
            ProductOperandName {
                text: "|impl_mod|".into(),
                source_span: SourceSpan::new(bindings_source, source_text::Span::new(0, 1)),
                ..Default::default()
            },
            ProductOperandName {
                text: "WorkerImpl".into(),
                source_span: SourceSpan::new(bindings_source, source_text::Span::new(0, 1)),
                ..Default::default()
            },
            ProductOperandName {
                text: "run".into(),
                source_span: SourceSpan::new(bindings_source, source_text::Span::new(0, 1)),
                ..Default::default()
            },
        ]);
        let argument_handle = graph.operands.insert(ProductStaticOperand {
            path: argument_path,
            ..Default::default()
        });
        let args_span = graph.static_arguments.insert_many([argument_handle]);
        let app_handle = graph.applications.insert(ProductStaticApplication {
            arguments: args_span,
            ..Default::default()
        });
        graph.root = graph.operands.insert(ProductStaticOperand {
            application: app_handle,
            ..Default::default()
        });

        let mut anchors = Vec::new();
        services
            .apply_arguments_with_anchors(
                &mut selected,
                &graph,
                bindings_source,
                |handle, declaration| anchors.push((handle, declaration)),
            )
            .expect("callback resolves across separate io/impl files");
        assert_eq!(anchors.len(), 1);
        assert_eq!(anchors[0].1.source_id, impl_source);
        graph.operands.get_mut(anchors[0].0).declaration = Some(anchors[0].1);

        let captured = crate::compile_product::retained_application::capture_from_side_tables(
            graph,
            &files,
            selected.identity().to_owned(),
        )
        .expect("capture preserves impl_source anchor");
        let anchored_sources: Vec<_> = captured
            .declaration_spans()
            .map(|span| captured.sources.get(span.source_id).unwrap().path.clone())
            .collect();
        assert_eq!(
            anchored_sources,
            vec![Path::new("sys/thread/thread.omg").into()]
        );

        let reanchored =
            crate::compile_product::retained_application::reanchor_retained_application_for_receiving_sources(
                &captured,
                &files,
                "|io|::ThreadIo::spawn",
                source_provenance::DependencyScope::Product,
            )
            .expect("reanchor succeeds when impl_source is loaded");
        services
            .apply_captured_arguments(&mut selected, &reanchored, Some(package))
            .expect("captured callback resolves directly from its anchor");

        // Negative twin: without `thread.omg` in the receiving SourceMap, reanchoring fails closed.
        let mut incomplete_files = SourceMap::default();
        incomplete_files.add_checked_instance(
            Path::new("sys/thread/thread_io.omg").to_path_buf(),
            "public boundary trait WorkerEntry { machine run() -> u64 reaches none; }\n\
             public boundary trait ThreadIo { machine spawn<const Entry: WorkerEntry::run>() -> u64 reaches ThreadIo; }\n",
            "sys".into(),
            Some(package),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        );
        assert!(
            crate::compile_product::retained_application::reanchor_retained_application_for_receiving_sources(
                &captured,
                &incomplete_files,
                "|io|::ThreadIo::spawn",
                source_provenance::DependencyScope::Product,
            )
            .is_err()
        );
    }
}
