//! Resolve the executed provider choices where the preparing Build can name its product.
use super::{PlanningSource, refusal};
use build_declarations::BuildEntryPath;
use build_execution::{CompileFailure, EvaluatedBuild};
use package_compilation::source_imports::{ProductQueryInputs, SuppliedBuildLibrary};
use semantic_vocabulary::source_selections::ProductTarget;
use source_compiler::{InterpretedProviderSelections, compile_product::ProductPolicyInputs};
use std::sync::Arc;

impl PlanningSource {
    pub(crate) fn successor_provider_selections(
        &mut self,
        entry: &BuildEntryPath,
        libraries: &[SuppliedBuildLibrary],
        evaluated: &EvaluatedBuild,
    ) -> Result<
        (
            InterpretedProviderSelections,
            Option<package_compilation::CompletedAnonymousSource>,
        ),
        CompileFailure,
    > {
        let build = &evaluated.configuration;
        let mut events = build
            .product_selection_requests
            .iter()
            .filter(|event| {
                event
                    .target
                    .is_none_or(|target| target == ProductTarget::Interpreter)
            })
            .cloned()
            .collect::<Vec<_>>();
        if events.is_empty() {
            return Ok((Default::default(), None));
        }
        let authors = self.query_authors.as_ref().ok_or_else(|| {
            refusal("the preparing Build has no recorded selection authors".into())
        })?;
        let dependencies = libraries
            .iter()
            .map(|library| library.dependency().clone())
            .collect();
        let incoming = self
            .supplied_libraries
            .iter()
            .map(|library| library.dependency().clone())
            .collect();
        let mut inputs = ProductQueryInputs::new(self.original.clone(), dependencies)
            .and_then(|inputs| inputs.with_prepared_build_dependencies(incoming))
            .map_err(refusal)?
            .with_successor_entry(entry.clone());
        for operand in events
            .iter()
            .flat_map(|event| event.request.operands.iter())
        {
            let author = authors.file_at(operand.source_span).ok_or_else(|| {
                refusal("the preparing Build lost the author of a provider operand".into())
            })?;
            inputs = inputs.with_declaration_path(
                author,
                operand.source_span.span,
                operand.path.as_bytes(),
            );
        }
        let (assembled, completed) = self.deferred.assemble_returned_successor(
            &inputs,
            &mut self.timings,
            &mut *self.preparation.catalogue()?,
        )?;
        let projected = &assembled.parsed().files;
        let activation_owner = build
            .selected_build_declaration()
            .and_then(|entry| projected.rejoined_source_id(entry.source()))
            .and_then(|id| projected.get(id))
            .and_then(|file| file.package_identity);
        let mut failure = None;
        let mut rejoin = |span: source_text::SourceSpan| match authors
            .file_at(span)
            .and_then(|source| projected.rejoined_source_id(source))
        {
            Some(id) => source_text::SourceSpan::new(id, span.span),
            None => {
                failure = Some(refusal(
                    "a provider selection no longer belongs to its preparing Build source".into(),
                ));
                span
            }
        };
        for event in &mut events {
            Arc::make_mut(&mut event.request).remap_source_spans(&mut rejoin);
            event.selecting_machine = event.selecting_machine.map(&mut rejoin);
            if let Some(environment) = &mut event.static_environment {
                Arc::make_mut(environment).remap_source_spans(&mut rejoin);
            }
        }
        if let Some(failure) = failure {
            return Err(failure);
        }
        let subject = completed.as_ref().map(|source| source.owner());
        let scope = SuppliedBuildLibrary::declaration_scope(libraries, subject).map(Arc::new);
        let declarations =
            assembled.prepare(&self.preparation, self.profile.target_name(), scope)?;
        let declared = events
            .iter()
            .map(|event| Arc::clone(&event.request))
            .collect::<Vec<_>>();
        let choices = declarations.interpreted_provider_selections(
            ProductPolicyInputs {
                activation_owner,
                activation: build.selected_build_declaration(),
                declared: &declared,
                executed: &events,
                ..Default::default()
            },
            subject,
        )?;
        Ok((choices, completed))
    }

    pub(crate) fn resolve_dependency_reaches(
        &mut self,
        named_source: &package_compilation::PackageCompilationInputs,
        dependencies: Vec<package_compilation::source_imports::ProductQueryDependency>,
        activation: &source_admission::RetainedDeclaration,
        returned: &mut build_execution::ReturnedBuild,
    ) -> Result<(), CompileFailure> {
        let (unique_events, request_indices) = collect_pending_reach_events(returned);
        if unique_events.is_empty() {
            return Ok(());
        }
        let authors = self.query_authors.as_ref().cloned().ok_or_else(|| {
            refusal("the Build has no recorded selection authors for Build::service".into())
        })?;
        let incoming = self
            .supplied_libraries
            .iter()
            .map(|library| library.dependency().clone())
            .collect();
        let mut query_inputs = ProductQueryInputs::new(self.original.clone(), dependencies)
            .and_then(|inputs| inputs.with_prepared_build_dependencies(incoming))
            .and_then(|inputs| inputs.with_named_source(Some(named_source.clone())))
            .map_err(refusal)?;
        query_inputs = attach_service_operands(query_inputs, &authors, &unique_events)?;
        let assembled = self.deferred.assemble_query(
            &query_inputs,
            &mut self.timings,
            &mut *self.preparation.catalogue()?,
        )?;
        let (rejoined_events, activation_owner) = rejoin_events(
            &assembled.parsed().files,
            &authors,
            activation,
            unique_events,
        )?;
        let scope = Some(Arc::new(
            named_source.declaration_scope(build_declarations::DependencyPurpose::Product),
        ));
        let declarations =
            assembled.prepare(&self.preparation, self.profile.target_name(), scope)?;
        let reaches = declarations.describe_boundary_services(
            &rejoined_events,
            activation_owner,
            Some(activation),
            Some(named_source.root()),
        )?;
        for (issuer, alias) in query_inputs.queried_file_aliases() {
            self.file_imports.use_queried_file(issuer, alias);
        }
        settle_pending_reaches(returned, &request_indices, &reaches)
    }

    pub(crate) fn resolve_successor_dependency_reaches(
        &mut self,
        entry: &BuildEntryPath,
        dependencies: Vec<package_compilation::source_imports::ProductQueryDependency>,
        activation: &source_admission::RetainedDeclaration,
        returned: &mut build_execution::ReturnedBuild,
    ) -> Result<(), CompileFailure> {
        let (unique_events, request_indices) = collect_pending_reach_events(returned);
        if unique_events.is_empty() {
            return Ok(());
        }
        let authors = self.query_authors.as_ref().cloned().ok_or_else(|| {
            refusal(
                "the preparing Build has no recorded selection authors for Build::service".into(),
            )
        })?;
        let incoming = self
            .supplied_libraries
            .iter()
            .map(|library| library.dependency().clone())
            .collect();
        let mut query_inputs = ProductQueryInputs::new(self.original.clone(), dependencies)
            .and_then(|inputs| inputs.with_prepared_build_dependencies(incoming))
            .map_err(refusal)?
            .with_successor_entry(entry.clone());
        query_inputs = attach_service_operands(query_inputs, &authors, &unique_events)?;
        let (assembled, completed) = self.deferred.assemble_returned_successor(
            &query_inputs,
            &mut self.timings,
            &mut *self.preparation.catalogue()?,
        )?;
        let (rejoined_events, activation_owner) = rejoin_events(
            &assembled.parsed().files,
            &authors,
            activation,
            unique_events,
        )?;
        let subject = completed.as_ref().map(|source| source.owner());
        let declarations =
            assembled.prepare(&self.preparation, self.profile.target_name(), None)?;
        let reaches = declarations.describe_boundary_services(
            &rejoined_events,
            activation_owner,
            Some(activation),
            subject,
        )?;
        for (issuer, alias) in query_inputs.queried_file_aliases() {
            self.file_imports.use_queried_file(issuer, alias);
        }
        settle_pending_reaches(returned, &request_indices, &reaches)
    }
}

fn collect_pending_reach_events(
    returned: &build_execution::ReturnedBuild,
) -> (
    Vec<source_compiler::representations::declaration_selection::ExecutedProductSelection>,
    Vec<(usize, Vec<usize>)>,
) {
    let mut unique = Vec::new();
    let mut request_indices = Vec::new();
    for (request_index, issued) in returned.requests().iter().enumerate() {
        if issued.pending_reach().is_empty() {
            continue;
        }
        let mut indices = Vec::with_capacity(issued.pending_reach().len());
        for selection in issued.pending_reach() {
            let index = if let Some(existing) = unique.iter().position(|item| item == selection) {
                existing
            } else {
                unique.push(selection.clone());
                unique.len() - 1
            };
            indices.push(index);
        }
        request_indices.push((request_index, indices));
    }
    (unique, request_indices)
}

fn attach_service_operands(
    mut inputs: ProductQueryInputs,
    authors: &source_compiler::representations::source_inputs::SourceMap,
    events: &[source_compiler::representations::declaration_selection::ExecutedProductSelection],
) -> Result<ProductQueryInputs, CompileFailure> {
    for operand in events
        .iter()
        .flat_map(|event| event.request.operands.iter())
    {
        let author = authors.file_at(operand.source_span).ok_or_else(|| {
            refusal("Build::service lost the author of its boundary service operand".into())
        })?;
        inputs =
            inputs.with_declaration_path(author, operand.source_span.span, operand.path.as_bytes());
        if let Some(graph) = &operand.application {
            for (span, alias) in graph.file_qualifiers() {
                let qualifier_author = authors.file_at(span).ok_or_else(|| {
                    refusal("Build::service argument lost the source of its file qualifier".into())
                })?;
                inputs = inputs.with_file_qualifier(qualifier_author, span.span, alias);
            }
        }
    }
    Ok(inputs)
}

fn rejoin_events(
    projected: &source_compiler::representations::source_inputs::SourceMap,
    authors: &source_compiler::representations::source_inputs::SourceMap,
    activation: &source_admission::RetainedDeclaration,
    mut events: Vec<
        source_compiler::representations::declaration_selection::ExecutedProductSelection,
    >,
) -> Result<
    (
        Vec<source_compiler::representations::declaration_selection::ExecutedProductSelection>,
        Option<semantic_vocabulary::PackageKeyIdentity>,
    ),
    CompileFailure,
> {
    let activation_owner = projected
        .rejoined_source_id(activation.source())
        .and_then(|id| projected.get(id))
        .and_then(|file| file.package_identity);
    let mut failure = None;
    let mut rejoin = |span: source_text::SourceSpan| match authors
        .file_at(span)
        .and_then(|source| projected.rejoined_source_id(source))
    {
        Some(id) => source_text::SourceSpan::new(id, span.span),
        None => {
            failure = Some(refusal(
                "a Build::service selection no longer belongs to its Build source".into(),
            ));
            span
        }
    };
    for event in &mut events {
        Arc::make_mut(&mut event.request).remap_source_spans(&mut rejoin);
        event.selecting_machine = event.selecting_machine.map(&mut rejoin);
        if let Some(environment) = &mut event.static_environment {
            Arc::make_mut(environment).remap_source_spans(&mut rejoin);
        }
    }
    if let Some(failure) = failure {
        return Err(failure);
    }
    Ok((events, activation_owner))
}

fn settle_pending_reaches(
    returned: &mut build_execution::ReturnedBuild,
    request_indices: &[(usize, Vec<usize>)],
    reaches: &[semantic_vocabulary::dependency_reach::DependencyReach],
) -> Result<(), CompileFailure> {
    let requests = returned.requests_mut();
    for (request_index, indices) in request_indices {
        let services = indices
            .iter()
            .flat_map(|&index| reaches[index].services().map(str::to_owned));
        let combined =
            semantic_vocabulary::dependency_reach::DependencyReach::from_checked_services(services);
        requests[*request_index]
            .settle_reach(combined)
            .map_err(refusal)?;
    }
    Ok(())
}
