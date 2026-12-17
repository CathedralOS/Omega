//! Describe the Product declarations mounted for a paused Build call and bind
//! each acquired graph to the Product registration that made it visible.
use super::{PlanningServices, PlanningSource, refusal};
use crate::build_execution::host::bindings::{BuildProductDescription, BuildProductQuery};
use crate::build_execution::{BuildDependencySelection, CompileFailure, TerminalBuildActivation};
use package_compilation::build_declarations::{BuildRequest, DependencyPurpose};
use package_compilation::source_imports::ProductQueryInputs;
use source_compiler::publication::TerminalBuildQueryOperation;
#[allow(unused_imports)]
use source_compiler::representations::source_inputs::SourceMap;
#[allow(unused_imports)]
use std::sync::Arc;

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
        let description: BuildProductDescription = {
            let _ = (&inputs, &authors, query);
            return Err(refusal(
                "legacy Product query description requires legacy-typed-trees".into(),
            ));
        };
        #[allow(unreachable_code)]
        for (issuer, alias) in inputs.queried_file_aliases() {
            self.file_imports.use_queried_file(issuer, alias);
        }
        Ok((description, selections))
    }
}
