//! Capture a dependency's Build choices over its own declaration index.
//! Source IDs are local to an assembly. Rejoin the author before following
//! a file alias, then retain the selected declaration, not the alias.
use super::{
    SideTableProviderSelectionIdentity, native_binding_declarations, provider_declarations,
    retained_application,
};
use crate::declaration_selection::{
    BuildOperation, BuildSelectionOrigin, CapturedNativeIntent, NativeBindingFormation,
    ProductDeclarationOperand,
};
use crate::{PackageHandoffDeclarations, StageSource, source_inputs::SourceMap};
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::CapturedNativeDeclaration;
use source_admission::RetainedDeclaration;
use source_provenance::DependencyScope;
use source_text::{SourceId, SourceSpan};
use symbols::SymbolKind;
use syntax_trees::item::Item;

fn invalid(reason: impl Into<String>) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason.into())
            .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing),
    ]
}

impl PackageHandoffDeclarations {
    pub fn capture(
        source: &StageSource<'_>,
        formations: &[NativeBindingFormation],
        authors: &SourceMap,
        timings: &mut crate::CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        let inputs = &source.product;
        let package = inputs
            .subject
            .ok_or_else(|| invalid("dependency handoff requires a named package"))?;
        let policy = &inputs.policy;
        let activation = policy
            .activation
            .ok_or_else(|| invalid("dependency handoff lost its Build activation"))?;
        let request =
            crate::driver::side_table_pipeline::SideTablePipelineRequest::from_stage_source(
                source, None, timings,
            )?;
        let indexed =
            syntax_trees_to_symbol_resolved_trees::index_product_declarations(request.resolution);
        if !indexed.is_ok() {
            return Err(indexed
                .side_table
                .refusals()
                .iter()
                .map(|refusal| {
                    Diagnostic::error(format!(
                        "package declaration resolution refused ({:?})",
                        refusal.kind
                    ))
                    .with_source_span(refusal.span)
                })
                .collect());
        }
        let syntax = &indexed.ast;
        let dense = &indexed.dense_index;
        let resolved = &indexed.side_table;
        let files = &source.parsed.files;
        let scope = DependencyScope::Product;
        let rejoin = |original: &source_admission::SourceFile| {
            let mut matches = files
                .selected_files()
                .filter(|file| file.continues_capture_of(original));
            let first = matches.next()?;
            matches.next().is_none().then_some(first.source_id)
        };
        let activated_file = rejoin(activation.source())
            .and_then(|id| files.get(id))
            .filter(|file| file.package_identity == Some(package))
            .ok_or_else(|| invalid("activation does not belong to the package"))?;
        let activation = RetainedDeclaration::from_retained_parts(
            activated_file.clone(),
            activation.span(),
            activation.kind(),
        )
        .map_err(invalid)?;
        let lookup = |operand: &ProductDeclarationOperand| -> Result<(Option<SourceId>, String),Vec<Diagnostic>> {
            let Some((alias, tail)) = operand.path.strip_prefix('|').and_then(|path| path.split_once("|::")) else {
                return Ok((None, operand.path.clone()));
            };
            let owner = authors.file_at(operand.source_span).and_then(rejoin)
                .ok_or_else(|| invalid(format!("missing selection author for {}",operand.path)))?;
            let mut targets = source.parsed.imports.iter().filter(|binding| binding.reference_source() == owner)
                .filter_map(|binding| binding.file_alias_target())
                .filter_map(|(name, id)| (name == alias).then_some(id));
            match (targets.next(),targets.next()) {
                (Some(id),None) => Ok((Some(id),tail.to_owned())),
                _ => Err(invalid(format!("{} requires one admitted file alias",operand.path))),
            }
        };
        let author = |span: SourceSpan, occurrence: SourceSpan| {
            let file = authors
                .file_at(span)
                .and_then(rejoin)
                .and_then(|id| files.get(id))
                .filter(|file| {
                    file.package_identity == Some(package)
                        && authors.source_is_selected(span.source_id)
                        && span.source_id == occurrence.source_id
                        && file
                            .source
                            .get(occurrence.span.start..occurrence.span.end)
                            .is_some()
                })
                .ok_or_else(|| invalid("Build selection lost its package author"))?;
            RetainedDeclaration::from_retained_parts(file.clone(), span.span, SymbolKind::Machine)
                .map_err(invalid)
        };
        let mut result = Self {
            providers: Vec::new(),
            native: Vec::new(),
            intents: Vec::new(),
            deferred_services: Vec::new(),
        };
        let provider_operand = |operand: &ProductDeclarationOperand, subject: bool| {
            let (target, name) = lookup(operand)?;
            let mut candidates = syntax
                .root_item_handles()
                .iter()
                .copied()
                .filter_map(|handle| {
                    let identifier = match syntax.root_item(handle) {
                        Item::Trait(definition) if subject && definition.is_boundary => {
                            &definition.name
                        }
                        Item::Machine(machine) if subject && machine.boundary => &machine.name,
                        Item::Conformance(record) if !subject => record.alias.as_ref()?,
                        _ => return None,
                    };
                    let id = identifier.source_span().source_id;
                    (identifier.as_str(syntax) == name
                        && target.is_none_or(|expected| id == expected)
                        && files.source_is_selected(id)
                        && files.get(id)?.dependency_scope == scope)
                        .then(|| resolved.item_symbol(dense, handle))
                        .flatten()
                });
            match (candidates.next(), candidates.next()) {
                (Some(symbol), None) if operand.application.is_none() => {
                    Ok(SideTableProviderSelectionIdentity {
                        symbol,
                        path: operand.path.clone(),
                    })
                }
                _ => Err(invalid(format!(
                    "{} requires one named Product declaration",
                    operand.path
                ))),
            }
        };
        for (ordinal, event) in policy.executed.iter().enumerate() {
            if event.request.operation != BuildOperation::ProviderSelection {
                continue;
            }
            event.request.validate_shape().map_err(invalid)?;
            let [slot, implementation] = event.request.operands.as_ref() else {
                return Err(invalid("provider selection lost its operands"));
            };
            let selecting = event
                .selecting_machine
                .ok_or_else(|| invalid("provider selection lost its author"))?;
            let occurrence = event.request.source_span;
            let origin = BuildSelectionOrigin::from_retained_parts(
                activation.clone(),
                author(selecting, occurrence)?,
                occurrence.span,
                Some(ordinal as u64),
            )
            .map_err(invalid)?;
            let choice = provider_declarations::form_provider_selection_from_side_tables(
                syntax,
                dense,
                resolved,
                files,
                scope,
                provider_operand(slot, true)?,
                None,
                provider_operand(implementation, false)?,
                None,
                event.target,
                event
                    .composition
                    .unwrap_or(semantic_vocabulary::source_selections::CompositionMode::Fused),
                occurrence,
            )
            .map_err(|error| vec![error])?;
            result.providers.push(
                provider_declarations::capture_provider_selection_from_side_tables(
                    syntax,
                    dense,
                    resolved,
                    files,
                    scope,
                    &choice.selection,
                    None,
                    None,
                    choice.composition_mode,
                    origin,
                )
                .map_err(invalid)?,
            );
        }
        let mut commitments = native_binding_declarations::service_commitments_from_side_tables(
            syntax, dense, resolved,
        );
        for event in policy.native_bindings {
            let request = &event.request;
            request.validate_shape().map_err(invalid)?;
            let [operand] = request.operands.as_ref() else {
                return Err(invalid("native binding lost its operand"));
            };
            if request.operation != BuildOperation::NativeBinding
                || !policy.declared.contains(request)
            {
                return Err(invalid("native binding lost its checked formation"));
            }
            let (target, path) = lookup(operand)?;
            let (owner, member) = path
                .split_once("::")
                .ok_or_else(|| invalid("expected a boundary requirement"))?;
            let mut matches = syntax
                .root_item_handles()
                .iter()
                .copied()
                .filter_map(|handle| {
                    let Item::Trait(definition) = syntax.root_item(handle) else {
                        return None;
                    };
                    let id = definition.name.source_span().source_id;
                    if !definition.is_boundary
                        || definition.name.as_str(syntax) != owner
                        || target.is_some_and(|expected| id != expected)
                        || !files.source_is_selected(id)
                        || files.get(id)?.dependency_scope != scope
                    {
                        return None;
                    }
                    let mut signatures = syntax
                        .tables
                        .items
                        .state_signatures(definition.machines)
                        .iter()
                        .map(|&signature| syntax.tables.items.state_signature(signature))
                        .filter(|signature| signature.name.as_str(syntax) == member);
                    let signature = signatures.next()?;
                    if signatures.next().is_some() {
                        return None;
                    }
                    Some((
                        resolved.item_symbol(dense, handle)?,
                        signature.name.source_span(),
                    ))
                });
            let (Some((symbol, span)), None) = (matches.next(), matches.next()) else {
                return Err(invalid(format!(
                    "native requirement {} has no unique declaration",
                    operand.path
                )));
            };
            let file = files
                .file_at(span)
                .ok_or_else(|| invalid("missing native requirement source"))?;
            let requirement = RetainedDeclaration::from_retained_parts(
                file.clone(),
                span.span,
                SymbolKind::State,
            )
            .map_err(invalid)?;
            let producer = author(event.selecting_machine, request.source_span)?;
            let formation = formations
                .iter()
                .find(|row| {
                    row.request == *request
                        && row.author == event.selecting_machine
                        && row.resolution_stratum == producer.source().resolution_stratum
                })
                .ok_or_else(|| invalid("native binding has no checked author and occurrence"))?;
            let mut identity = path.to_owned();
            let application = if let Some(graph) = &operand.application {
                let arguments = graph
                    .names
                    .iter()
                    .filter(|(_, name)| {
                        name.source_span.span.start >= operand.source_span.span.start
                    })
                    .map(|(_, name)| name.text.as_str())
                    .collect::<Vec<_>>();
                identity.push_str(&format!("<{}>", arguments.join("::")));
                Some(
                    retained_application::capture_from_side_tables(
                        (**graph).clone(),
                        authors,
                        identity.clone(),
                    )
                    .map_err(invalid)?,
                )
            } else {
                None
            };
            result.intents.push(CapturedNativeIntent {
                declaration: u32::try_from(result.native.len())
                    .map_err(|_| invalid("too many native declarations"))?,
                target: event.target,
                locator: event.locator.clone(),
            });
            result.native.push(CapturedNativeDeclaration {
                application,
                source: formation.seal(package).map_err(invalid)?,
                requirement,
                requirement_identity: identity,
                service_declaration: commitments(symbol).map_err(|error| vec![error])?,
                dependency_alias: None,
            });
        }
        Ok(result)
    }
}
