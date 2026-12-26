//! Describe the Product declarations mounted for a paused Build call and bind
//! each acquired graph to the Product registration that made it visible.

// Support module for `planning::source`: answers paused `TerminalBuildStep::Query`
// requests by assembling the queried Product syntax on demand, verifying that
// dependency registrations match the activation's issued requests 1:1, and
// resolving entry/schema/provider/member queries back to the Build activation.

use super::{PlanningServices, PlanningSource, RetainedMemberQueryEntry, refusal};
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
                BuildRequest::ArtifactOnly | BuildRequest::Dependency { .. } => None,
            });
        let mut selections = Vec::with_capacity(dependencies.len());
        let mut dependency_aliases = Vec::with_capacity(dependencies.len());
        for (request_ordinal, dependency) in dependencies.iter().enumerate() {
            let alias = issued.next().ok_or_else(|| {
                refusal("Product query received an unregistered dependency".into())
            })?;
            let package = dependency.inputs.root();
            let alias = alias
                .map(|alias| alias.as_str())
                .or_else(|| dependency.inputs.package_name(package));
            if alias != Some(dependency.alias.as_ref()) || dependency.generated.is_some() {
                return Err(refusal(
                    "internal compiler error: Product query dependency does not match its source registration"
                        .into(),
                ));
            }
            dependency_aliases.push((dependency.alias.clone(), package));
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
        let occurrence = if query.selection.is_none()
            && authors.file_at(query.occurrence).is_some_and(|file| {
                file.origin.is_toolchain()
                    && source_admission::source_identity::is_build_prelude_path(&file.path)
            }) {
            activation
                .query_caller()
                .ok_or_else(|| refusal("Product query lost its wrapper caller".into()))?
        } else {
            query.occurrence
        };
        let mut inputs = match query.operation {
            TerminalBuildQueryOperation::Parameter
            | TerminalBuildQueryOperation::Field
            | TerminalBuildQueryOperation::Case
            | TerminalBuildQueryOperation::Entry
            | TerminalBuildQueryOperation::Schema
            | TerminalBuildQueryOperation::Provider => {
                let author = authors.file_at(occurrence).ok_or_else(|| {
                    refusal("Product query lost its authored source occurrence".into())
                })?;
                inputs.with_declaration_path(author, occurrence.span, &query.path)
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
        let is_member_query = matches!(
            query.operation,
            TerminalBuildQueryOperation::Parameter
                | TerminalBuildQueryOperation::Field
                | TerminalBuildQueryOperation::Case
        );
        if is_member_query {
            let existing_handle =
                self.retained_member_queries
                    .iter()
                    .find_map(|(handle, entry)| {
                        entry
                            .as_ref()
                            .is_some_and(|retained| retained.inputs == inputs)
                            .then_some(handle)
                    });
            let handle = if let Some(handle) = existing_handle {
                handle
            } else {
                let assembled = self.deferred.assemble_query(
                    &inputs,
                    &mut self.timings,
                    &mut *self.preparation.catalogue()?,
                )?;
                let parsed = assembled.parsed();
                let primary = parsed.roots.first().copied().ok_or_else(|| {
                    refusal("Product query assembled without a root source".into())
                })?;
                let request = parsed.clone().into_side_table_request(primary)?;
                let mount = request.into_retained_member_mount()?;
                let queried_file_aliases: std::sync::Arc<
                    [(source_admission::SourceFile, std::sync::Arc<str>)],
                > = inputs
                    .queried_file_aliases()
                    .map(|(issuer, alias)| (issuer.clone(), std::sync::Arc::from(alias)))
                    .collect();
                self.retained_member_queries
                    .insert(Some(RetainedMemberQueryEntry {
                        inputs,
                        mount,
                        queried_file_aliases,
                    }))
            };
            let entry = self
                .retained_member_queries
                .get_mut(handle)
                .as_mut()
                .ok_or_else(|| refusal("Product member query lost its retained mount".into()))?;
            let description =
                describe_member_with_mount(&mut entry.mount, &authors, query, &dependency_aliases)?;
            for (issuer, alias) in entry.queried_file_aliases.iter() {
                self.file_imports.use_queried_file(issuer, alias.as_ref());
            }
            return Ok((description, selections));
        }
        let assembled = self.deferred.assemble_query(
            &inputs,
            &mut self.timings,
            &mut *self.preparation.catalogue()?,
        )?;
        let parsed = assembled.parsed();
        let primary = parsed
            .roots
            .first()
            .copied()
            .ok_or_else(|| refusal("Product query assembled without a root source".into()))?;
        let description = describe_from_syntax(
            parsed.root_items(primary)?,
            &parsed.files,
            &parsed.imports,
            &authors,
            occurrence,
            query,
        )
        .map_err(refusal)?;
        for (issuer, alias) in inputs.queried_file_aliases() {
            self.file_imports.use_queried_file(issuer, alias);
        }
        Ok((description, selections))
    }
}

fn resolve_target_source(
    files: &SourceMap,
    bindings: &[SourceScopedTopLevelBinding],
    occurrence: SourceSpan,
    qualifier: Option<&str>,
    operation: TerminalBuildQueryOperation,
    path_str: &str,
) -> Result<Option<SourceId>, String> {
    let Some(alias) = qualifier else {
        return Ok(None);
    };
    let mut matched = bindings.iter().filter_map(|binding| {
        if binding.reference_source() != occurrence.source_id {
            return None;
        }
        let (bound_alias, target_source) = binding.file_alias_target()?;
        if bound_alias != alias {
            return None;
        }
        let target_file = files.get(target_source)?;
        (files.source_is_selected(target_source)
            && target_file.dependency_scope == source_provenance::DependencyScope::Product)
            .then_some(target_source)
    });
    match (matched.next(), matched.next()) {
        (Some(target), None) => Ok(Some(target)),
        (None, _) => {
            let kind = match operation {
                TerminalBuildQueryOperation::Entry => "entry",
                TerminalBuildQueryOperation::Schema => "schema",
                TerminalBuildQueryOperation::Provider => "provider",
                TerminalBuildQueryOperation::Parameter => "parameter",
                TerminalBuildQueryOperation::Field => "field",
                TerminalBuildQueryOperation::Case => "case",
                TerminalBuildQueryOperation::SchemaPath => "schema path",
                TerminalBuildQueryOperation::ProviderPath => "provider path",
            };
            Err(format!(
                "product {kind} `{path_str}` is not a product declaration visible from this build occurrence's package"
            ))
        }
        _ => Err(format!(
            "Product query file qualifier `|{alias}|` is ambiguous"
        )),
    }
}

/// The interpreter supplies the checked selection from this activation. Join its
/// author and operand to the named Product mount before asking for a typed member.
fn describe_member_with_mount(
    mount: &mut source_compiler::compile_product::RetainedProductMemberMount,
    authors: &SourceMap,
    query: &BuildProductQuery,
    dependency_aliases: &[(Box<str>, semantic_vocabulary::PackageKeyIdentity)],
) -> Result<BuildProductDescription, CompileFailure> {
    use source_compiler::compile_product::CheckedProductMember;

    let selected = query
        .selection
        .as_deref()
        .ok_or_else(|| refusal("Product description lost its designated operand".into()))?;
    let selecting = member_origin(query, selected).map_err(refusal)?;
    let files = mount.sources();
    let source = authors
        .file_at(query.occurrence)
        .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Build)
        .ok_or_else(|| refusal("Product description lost its Build source".into()))?;
    let rejoined = files
        .rejoined_source_id(source)
        .ok_or_else(|| refusal("Product description lost its admitted author".into()))?;
    let remap_span = |span: SourceSpan| {
        authors
            .file_at(span)
            .and_then(|file| files.rejoined_source_id(file))
            .map(|id| SourceSpan::new(id, span.span))
            .unwrap_or_else(|| SourceSpan::new(rejoined, span.span))
    };
    let mut request = selected.clone();
    request.remap_source_spans(remap_span);
    let mut static_environment = query.static_environment.as_deref().cloned();
    if let Some(env) = &mut static_environment {
        env.remap_source_spans(remap_span);
    }
    let selecting = SourceSpan::new(rejoined, selecting.span);
    let checked = mount.checked_product_member(
        &request,
        selecting,
        static_environment.as_ref(),
        dependency_aliases,
    )?;
    Ok(match checked {
        CheckedProductMember::Parameter(description) => {
            BuildProductDescription::Parameter(description)
        }
        CheckedProductMember::Field(description) => BuildProductDescription::Field(description),
        CheckedProductMember::Case(description) => BuildProductDescription::Case(description),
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
    Ok(selecting)
}

fn describe_from_syntax<'syntax>(
    root_items: impl Iterator<Item = (Option<SourceId>, &'syntax SyntaxTrees, &'syntax Item)>,
    files: &SourceMap,
    bindings: &[SourceScopedTopLevelBinding],
    authors: &SourceMap,
    occurrence: SourceSpan,
    query: &BuildProductQuery,
) -> Result<BuildProductDescription, String> {
    let path_str = std::str::from_utf8(&query.path)
        .map_err(|_| "Product query path is not valid UTF-8".to_owned())?;
    let path = semantic_vocabulary::SourceLocator::parse(path_str)
        .ok_or_else(|| format!("invalid Product query path `{path_str}`"))?;
    let author = authors
        .file_at(occurrence)
        .ok_or("Product query lost its author")?;
    let selected = files
        .rejoined_source_id(author)
        .ok_or("Product query lost its importing file")?;
    let occurrence = SourceSpan::new(selected, occurrence.span);
    let target_source = resolve_target_source(
        files,
        bindings,
        occurrence,
        path.alias,
        query.operation,
        path_str,
    )?;
    let supplier = files.product_owner_at(occurrence);
    use TerminalBuildQueryOperation::{Entry, Provider, Schema};
    let mut matches = root_items.filter_map(|(admitted, syntax, item)| {
        let (identifier, public, kind) = match (query.operation, item) {
            (Entry, Item::Machine(machine)) => {
                (&machine.name, machine.is_public, SymbolKind::Machine)
            }
            (Schema, Item::Data(data)) => (&data.name, data.is_public, SymbolKind::Data),
            (Schema, Item::TypeAlias(alias)) => (&alias.name, alias.is_public, SymbolKind::Data),
            (Provider, Item::Conformance(provider)) => (
                provider.alias.as_ref()?,
                provider.is_public,
                SymbolKind::Conformance,
            ),
            _ => return None,
        };
        let written = identifier.source_span();
        let span = SourceSpan::new(admitted.unwrap_or(written.source_id), written.span);
        if identifier.as_str(syntax) != path.declaration
            || target_source.is_some_and(|source| source != span.source_id)
        {
            return None;
        }
        let file = files.get(span.source_id)?;
        let visible = match supplier {
            Some(owner) => files.product_description_visible(owner, file, public),
            None => {
                files.source_is_selected(span.source_id)
                    && file.dependency_scope == source_provenance::DependencyScope::Product
                    && (files.same_package(occurrence, span) || (public && target_source.is_some()))
            }
        };
        (visible && files.reference_can_see_stratum(occurrence, span)).then_some((file, span, kind))
    });
    match query.operation {
        Entry | Schema | Provider => {
            let (file, span, kind) = matches.next().ok_or_else(|| {
                let kind = match query.operation {
                    TerminalBuildQueryOperation::Entry => "entry",
                    TerminalBuildQueryOperation::Schema => "schema",
                    TerminalBuildQueryOperation::Provider => "provider",
                    TerminalBuildQueryOperation::Parameter => "parameter",
                    TerminalBuildQueryOperation::Field => "field",
                    TerminalBuildQueryOperation::Case => "case",
                    TerminalBuildQueryOperation::SchemaPath => "schema path",
                    TerminalBuildQueryOperation::ProviderPath => "provider path",
                };
                format!(
                    "product {kind} `{path_str}` is not a product declaration visible from this build occurrence's package"
                )
            })?;
            if matches.next().is_some() {
                return Err(format!(
                    "Product query `{path_str}` is ambiguous in selected Product sources"
                ));
            }
            let declaration =
                RetainedDeclaration::from_source_occurrence(file.clone(), span.span, kind);
            if query.operation == Entry {
                let slot = query
                    .slot
                    .as_deref()
                    .ok_or("Product entry query has no slot")?;
                return Ok(BuildProductDescription::Entry(DescribedProductEntry {
                    declaration,
                    machine_name: Box::from(path.declaration),
                    slot: Box::from(
                        std::str::from_utf8(slot)
                            .map_err(|_| "Product entry query slot is not valid UTF-8")?,
                    ),
                }));
            }
            // Directory namespaces come from the admitted package, independent of import aliases.
            let filename = file.logical_filename()?;
            let canonical_path: Box<str> = match filename.rsplit_once('/') {
                Some((directory, _)) => {
                    format!("{}::{}", directory.replace('/', "::"), path.declaration)
                        .into_boxed_str()
                }
                None => Box::from(path.declaration),
            };
            if query.operation == Schema {
                Ok(BuildProductDescription::Schema(DescribedProductSchema {
                    declaration,
                    canonical_path,
                }))
            } else {
                Ok(BuildProductDescription::Provider(
                    DescribedProductProvider {
                        declaration,
                        canonical_path,
                    },
                ))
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
            operands: std::sync::Arc::from([ProductDeclarationOperand {
                path: Box::from(path),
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
        let mut operands = moved.operands.to_vec();
        operands[0].source_span.span.start -= 30;
        moved.operands = std::sync::Arc::from(operands);
        let call = query(TerminalBuildQueryOperation::Parameter, &moved);
        assert!(member_origin(&call, &moved).is_err());
    }
}
