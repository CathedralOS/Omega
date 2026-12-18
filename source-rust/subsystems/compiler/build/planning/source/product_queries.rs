//! Describe the Product declarations mounted for a paused Build call and bind
//! each acquired graph to the Product registration that made it visible.

// Support module for `planning::source`: answers paused `TerminalBuildStep::Query`
// requests by assembling the queried Product syntax on demand, verifying that
// dependency registrations match the activation's issued requests 1:1, and
// resolving entry/schema/provider/member queries back to the Build activation.

use super::{PlanningServices, PlanningSource, refusal};
use crate::build_execution::host::bindings::{BuildProductDescription, BuildProductQuery};
use crate::build_execution::{BuildDependencySelection, CompileFailure, TerminalBuildActivation};
use package_compilation::build_declarations::{BuildRequest, DependencyPurpose};
use package_compilation::source_imports::ProductQueryInputs;
use source_admission::RetainedDeclaration;
use source_compiler::publication::TerminalBuildQueryOperation;
use source_compiler::representations::declaration_selection::{
    DescribedProductEntry, DescribedProductProvider, DescribedProductSchema,
    ProductDeclarationRequest,
};
use source_compiler::representations::source_inputs::SourceMap;
use source_compiler::representations::source_symbols::SourceScopedTopLevelBinding;
use source_text::{SourceId, SourceSpan};
use symbols::SymbolKind;
use syntax_trees::SyntaxTrees;
use syntax_trees::item::Item;

impl PlanningSource {
    pub(crate) fn describe_product(
        &mut self,
        activation: &TerminalBuildActivation,
        query: &BuildProductQuery,
        services: &mut impl PlanningServices,
    ) -> Result<(BuildProductDescription, Vec<BuildDependencySelection>), CompileFailure> {
        let dependencies = services.query_dependencies(activation, query)?;
        let mut issued = activation
            .requests()
            .iter()
            .filter_map(|issued| match issued.request() {
                BuildRequest::Dependency {
                    purpose: DependencyPurpose::Product,
                    alias,
                    ..
                } => Some(alias.as_ref()),
                _ => None,
            });
        let mut selections = Vec::with_capacity(dependencies.len());
        for (request_ordinal, dependency) in dependencies.iter().enumerate() {
            let alias = issued.next().ok_or_else(|| {
                refusal("Product query received an unregistered dependency".into())
            })?;
            let package = dependency.inputs.root();
            let alias = alias
                .map(|alias| alias.as_str())
                .or_else(|| dependency.inputs.package_name(package));
            if alias != Some(dependency.alias.as_str()) || dependency.generated.is_some() {
                return Err(refusal(
                    "internal compiler error: Product query dependency does not match its source registration"
                        .into(),
                ));
            }
            selections.push(BuildDependencySelection {
                purpose: DependencyPurpose::Product,
                request_ordinal,
                package,
            });
        }
        if issued.next().is_some() {
            return Err(refusal(
                "Product query is missing an issued dependency".into(),
            ));
        }

        let named = query
            .operation
            .requires_named_source()
            .then(|| self.named_source(activation, services))
            .transpose()?;
        let libraries = self
            .supplied_libraries
            .iter()
            .map(|library| library.dependency().clone())
            .collect();
        let inputs = ProductQueryInputs::new(self.original.clone(), dependencies)
            .and_then(|inputs| inputs.with_prepared_build_dependencies(libraries))
            .and_then(|inputs| inputs.with_named_source(named))
            .map_err(refusal)?;
        let authors =
            self.query_authors.as_ref().cloned().ok_or_else(|| {
                refusal("Product query lost its authored source occurrence".into())
            })?;
        let mut inputs = match query.operation {
            TerminalBuildQueryOperation::Parameter
            | TerminalBuildQueryOperation::Field
            | TerminalBuildQueryOperation::Case
            | TerminalBuildQueryOperation::Entry
            | TerminalBuildQueryOperation::Schema
            | TerminalBuildQueryOperation::Provider => {
                let author = authors.file_at(query.occurrence).ok_or_else(|| {
                    refusal("Product query lost its authored source occurrence".into())
                })?;
                inputs.with_declaration_path(author, query.occurrence.span, &query.path)
            }
            TerminalBuildQueryOperation::SchemaPath | TerminalBuildQueryOperation::ProviderPath => {
                inputs
            }
        };
        for operand in query
            .selection
            .iter()
            .flat_map(|request| request.operands.iter())
        {
            if let Some(graph) = &operand.application {
                for (span, alias) in graph.file_qualifiers() {
                    let author = authors.file_at(span).ok_or_else(|| {
                        refusal(
                            "Product member argument lost the source of its file qualifier".into(),
                        )
                    })?;
                    inputs = inputs.with_file_qualifier(author, span.span, alias);
                }
            }
        }
        let assembled = self.deferred.assemble_query(
            &inputs,
            &mut self.timings,
            &mut *self.preparation.catalogue()?,
        )?;
        let parsed = assembled.parsed().clone();
        let primary = parsed
            .roots
            .first()
            .copied()
            .ok_or_else(|| refusal("Product query assembled without a root source".into()))?;
        let request = parsed.into_side_table_request(primary)?;
        let description = if matches!(
            query.operation,
            TerminalBuildQueryOperation::Parameter | TerminalBuildQueryOperation::Field
        ) {
            describe_member(request, &authors, query)?
        } else {
            let files =
                request.resolution.sources.as_deref().ok_or_else(|| {
                    refusal("Product query assembled without a source map".into())
                })?;
            describe_from_syntax(
                &request.resolution.syntax,
                files,
                &request.resolution.top_level_bindings,
                &authors,
                query,
            )
            .map_err(refusal)?
        };
        for (issuer, alias) in inputs.queried_file_aliases() {
            self.file_imports.use_queried_file(issuer, alias);
        }
        Ok((description, selections))
    }
}

fn resolve_target_source(
    files: &SourceMap,
    bindings: &[SourceScopedTopLevelBinding],
    authors: &SourceMap,
    occurrence: source_text::SourceSpan,
    qualifier: Option<&str>,
) -> Result<Option<SourceId>, String> {
    let Some(alias) = qualifier else {
        return Ok(None);
    };
    let author = authors
        .file_at(occurrence)
        .ok_or_else(|| "Product query lost its authored source occurrence".to_owned())?;
    let rejoined_owner = files.rejoined_source_id(author).ok_or_else(|| {
        format!("Product query file qualifier `|{alias}|` lost its importing file")
    })?;
    let matched: Vec<SourceId> = bindings
        .iter()
        .filter_map(|binding| {
            if binding.reference_source() != rejoined_owner {
                return None;
            }
            let (bound_alias, target_source) = binding.file_alias_target()?;
            (bound_alias == alias).then_some(target_source)
        })
        .collect();
    match matched.as_slice() {
        [target] => Ok(Some(*target)),
        [] => Err(format!(
            "Product query file qualifier `|{alias}|` is not bound in scope"
        )),
        _ => Err(format!(
            "Product query file qualifier `|{alias}|` is ambiguous"
        )),
    }
}

/// The interpreter supplies the checked selection from this activation. Join its
/// author and operand to the named Product mount before asking for a typed member.
fn describe_member(
    product: source_compiler::SideTablePipelineRequest,
    authors: &SourceMap,
    query: &BuildProductQuery,
) -> Result<BuildProductDescription, CompileFailure> {
    use source_compiler::compile_product::CheckedProductMember;

    let selected = query
        .selection
        .as_deref()
        .ok_or_else(|| refusal("Product description lost its designated operand".into()))?;
    let selecting = member_origin(query, selected).map_err(refusal)?;
    let files = product
        .resolution
        .sources
        .as_deref()
        .ok_or_else(|| refusal("Product query assembled without a source map".into()))?;
    let source = authors
        .file_at(query.occurrence)
        .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Build)
        .ok_or_else(|| refusal("Product description lost its Build source".into()))?;
    let rejoined = files
        .rejoined_source_id(source)
        .ok_or_else(|| refusal("Product description lost its admitted author".into()))?;
    let mut request = selected.clone();
    request.remap_source_spans(|span| SourceSpan::new(rejoined, span.span));
    let selecting = SourceSpan::new(rejoined, selecting.span);
    let checked = product.checked_product_member(&request, selecting)?;
    Ok(match checked {
        CheckedProductMember::Parameter(description) => {
            BuildProductDescription::Parameter(description)
        }
        CheckedProductMember::Field(description) => BuildProductDescription::Field(description),
    })
}

/// Support direct file-qualified names first. Applied owners also require their
/// static argument graph and its lexical environment to be rejoined.
fn member_origin(
    query: &BuildProductQuery,
    selected: &ProductDeclarationRequest,
) -> Result<SourceSpan, String> {
    selected.validate_shape()?;
    let [operand] = selected.operands.as_ref() else {
        return Err("Product description requires one designated operand".into());
    };
    let selecting = query
        .selecting_machine
        .ok_or("Product description lost its selecting machine")?;
    let occurrence = query.occurrence;
    if selected.source_span != occurrence
        || Some(selected.operation) != query.operation.declaration_operation()
        || selecting.source_id != occurrence.source_id
        || selecting.span.is_empty()
        || operand.source_span.source_id != occurrence.source_id
        || operand.source_span.span.start < occurrence.span.start
        || operand.source_span.span.end > occurrence.span.end
        || operand.path.as_bytes() != query.path
        || query.slot.is_some()
    {
        return Err("Product description changed its authored selection".into());
    }
    if operand.application.is_some() || query.static_environment.is_some() {
        return Err("Product description requires a checked applied owner".into());
    }
    Ok(selecting)
}

fn describe_from_syntax(
    syntax: &SyntaxTrees,
    files: &SourceMap,
    bindings: &[SourceScopedTopLevelBinding],
    authors: &SourceMap,
    query: &BuildProductQuery,
) -> Result<BuildProductDescription, String> {
    let path_str = std::str::from_utf8(&query.path)
        .map_err(|_| "Product query path is not valid UTF-8".to_owned())?;
    let path = semantic_vocabulary::SourceLocator::parse(path_str)
        .ok_or_else(|| format!("invalid Product query path `{path_str}`"))?;
    let target_source =
        resolve_target_source(files, bindings, authors, query.occurrence, path.alias)?;
    match query.operation {
        TerminalBuildQueryOperation::Entry => {
            let slot_bytes = query
                .slot
                .as_deref()
                .ok_or_else(|| "Product entry query has no slot".to_owned())?;
            let slot = std::str::from_utf8(slot_bytes)
                .map_err(|_| "Product entry query slot is not valid UTF-8".to_owned())?;
            let mut matches = Vec::new();
            for &handle in syntax.root_item_handles() {
                let Item::Machine(machine) = syntax.root_item(handle) else {
                    continue;
                };
                if machine.name.as_str(syntax) != path.declaration {
                    continue;
                }
                let span = machine.name.source_span();
                if let Some(required_source) = target_source
                    && span.source_id != required_source
                {
                    continue;
                }
                let Some(file) = files.get(span.source_id) else {
                    continue;
                };
                if !files.source_is_selected(span.source_id)
                    || file.dependency_scope != source_provenance::DependencyScope::Product
                {
                    continue;
                }
                matches.push((
                    file.clone(),
                    span.span,
                    machine.name.as_str(syntax).to_owned(),
                ));
            }
            match matches.as_slice() {
                [(file, span, machine_name)] => {
                    Ok(BuildProductDescription::Entry(DescribedProductEntry {
                        declaration: RetainedDeclaration::from_source_occurrence(
                            file.clone(),
                            *span,
                            SymbolKind::Machine,
                        ),
                        machine_name: machine_name.clone(),
                        slot: slot.to_owned(),
                    }))
                }
                [] => Err(format!(
                    "Product entry query `{path_str}` did not match any selected Product machine"
                )),
                _ => Err(format!(
                    "Product entry query `{path_str}` is ambiguous in selected Product sources"
                )),
            }
        }
        TerminalBuildQueryOperation::Schema => {
            let mut matches = Vec::new();
            for &handle in syntax.root_item_handles() {
                let (name, span) = match syntax.root_item(handle) {
                    Item::Data(data) => (data.name.as_str(syntax), data.name.source_span()),
                    Item::TypeAlias(alias) => (alias.name.as_str(syntax), alias.name.source_span()),
                    _ => continue,
                };
                if name != path.declaration {
                    continue;
                }
                if let Some(required_source) = target_source
                    && span.source_id != required_source
                {
                    continue;
                }
                let Some(file) = files.get(span.source_id) else {
                    continue;
                };
                if !files.source_is_selected(span.source_id)
                    || file.dependency_scope != source_provenance::DependencyScope::Product
                {
                    continue;
                }
                matches.push((file.clone(), span.span, name.to_owned()));
            }
            match matches.as_slice() {
                [(file, span, canonical_path)] => {
                    Ok(BuildProductDescription::Schema(DescribedProductSchema {
                        declaration: RetainedDeclaration::from_source_occurrence(
                            file.clone(),
                            *span,
                            SymbolKind::Data,
                        ),
                        canonical_path: canonical_path.clone(),
                    }))
                }
                [] => Err(format!(
                    "Product schema query `{path_str}` did not match any selected Product schema"
                )),
                _ => Err(format!(
                    "Product schema query `{path_str}` is ambiguous in selected Product sources"
                )),
            }
        }
        TerminalBuildQueryOperation::Provider => {
            let mut matches = Vec::new();
            for &handle in syntax.root_item_handles() {
                let (name, span, kind) = match syntax.root_item(handle) {
                    Item::Conformance(conformance) => (
                        conformance.trait_name.as_str(syntax),
                        conformance.trait_name.source_span(),
                        SymbolKind::Conformance,
                    ),
                    Item::Data(data) => (
                        data.name.as_str(syntax),
                        data.name.source_span(),
                        SymbolKind::Data,
                    ),
                    Item::Machine(machine) => (
                        machine.name.as_str(syntax),
                        machine.name.source_span(),
                        SymbolKind::Machine,
                    ),
                    _ => continue,
                };
                if name != path.declaration {
                    continue;
                }
                if let Some(required_source) = target_source
                    && span.source_id != required_source
                {
                    continue;
                }
                let Some(file) = files.get(span.source_id) else {
                    continue;
                };
                if !files.source_is_selected(span.source_id)
                    || file.dependency_scope != source_provenance::DependencyScope::Product
                {
                    continue;
                }
                matches.push((file.clone(), span.span, kind, name.to_owned()));
            }
            match matches.as_slice() {
                [(file, span, kind, canonical_path)] => Ok(BuildProductDescription::Provider(
                    DescribedProductProvider {
                        declaration: RetainedDeclaration::from_source_occurrence(
                            file.clone(),
                            *span,
                            *kind,
                        ),
                        canonical_path: canonical_path.clone(),
                    },
                )),
                [] => Err(format!(
                    "Product provider query `{path_str}` did not match any selected Product provider"
                )),
                _ => Err(format!(
                    "Product provider query `{path_str}` is ambiguous in selected Product sources"
                )),
            }
        }
        TerminalBuildQueryOperation::Parameter | TerminalBuildQueryOperation::Field => {
            Err("Product member descriptions require checked headers".into())
        }
        TerminalBuildQueryOperation::Case => Err(format!(
            "side-table Product case query `{path_str}` requires a typed case descriptor"
        )),
        TerminalBuildQueryOperation::SchemaPath | TerminalBuildQueryOperation::ProviderPath => {
            Err("description inspection belongs to its issuing Build activation".into())
        }
    }
}

#[cfg(test)]
mod member_tests {
    use super::*;
    use source_compiler::representations::declaration_selection::{
        BuildOperation, ProductDeclarationOperand,
    };
    use source_text::Span;

    fn selection(operation: BuildOperation, path: &str) -> ProductDeclarationRequest {
        ProductDeclarationRequest {
            operation,
            source_span: SourceSpan::new(SourceId(5), Span::new(20, 120)),
            operands: Box::new([ProductDeclarationOperand {
                path: path.to_owned(),
                source_span: SourceSpan::new(SourceId(5), Span::new(40, 40 + path.len())),
                application: None,
            }]),
        }
    }

    fn query(
        operation: TerminalBuildQueryOperation,
        request: &ProductDeclarationRequest,
    ) -> BuildProductQuery {
        BuildProductQuery {
            operation,
            occurrence: request.source_span,
            path: request.operands[0].path.as_bytes().to_vec(),
            selecting_machine: Some(SourceSpan::new(SourceId(5), Span::new(1, 6))),
            slot: None,
            static_environment: None,
            selection: Some(std::sync::Arc::new(request.clone())),
        }
    }

    #[test]
    fn a_field_request_cannot_supply_a_parameter_result() {
        let field = selection(BuildOperation::FieldDescription, "|api|::Table::invoke");
        let call = query(TerminalBuildQueryOperation::Field, &field);
        assert_eq!(
            member_origin(&call, &field).unwrap(),
            call.selecting_machine.unwrap()
        );
        let wrong = query(TerminalBuildQueryOperation::Parameter, &field);
        assert!(member_origin(&wrong, &field).is_err());
    }

    #[test]
    fn a_formal_stays_with_its_author_and_operand() {
        let request = selection(
            BuildOperation::ParameterDescription,
            "|api|::Query::invoke::table",
        );
        let mut call = query(TerminalBuildQueryOperation::Parameter, &request);
        assert_eq!(
            member_origin(&call, &request).unwrap(),
            call.selecting_machine.unwrap()
        );
        call.selecting_machine.as_mut().unwrap().source_id = SourceId(7);
        assert!(member_origin(&call, &request).is_err());
        let mut call = query(TerminalBuildQueryOperation::Parameter, &request);
        call.path = b"|other|::Query::invoke::table".to_vec();
        assert!(member_origin(&call, &request).is_err());
        let mut moved = request.clone();
        moved.operands[0].source_span.span.start -= 30;
        let call = query(TerminalBuildQueryOperation::Parameter, &moved);
        assert!(member_origin(&call, &moved).is_err());
    }
}
