//! Root service audits come from the Build events that actually ran. Each
//! event names an original Build occurrence and an exact visible boundary
//! declaration. Admission checks that each executed audit can be retained
//! as a declaration in the accepted Product source.

use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::ExecutedProductSelection;
use crate::declaration_selection::ProductDeclarationRequest;
use crate::declaration_selection::ProductOperandRole;
use crate::source_state::TypedTrees;
use crate::source_state::product_operand::{ProductDeclarationLookup, ProductRequestAuthors};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::ServiceReachId;
use source_declarations::source_selections::TestGroupRegistration;
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use symbols::SymbolHandle;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`AdmittedProductDeclarations`] keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct SideTableAdmittedProductDeclarations {
    pub service_audits: Vec<SymbolId>,
    pub deferred_services: Vec<(String, Vec<String>)>,
}

fn find_unique_boundary_trait_in_syntax(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    path: &str,
) -> Option<(SymbolId, String)> {
    let tail_name = path.rsplit("::").next().unwrap_or(path);
    let mut matches = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                return None;
            };
            if !definition.is_boundary || definition.name.as_str(syntax) != tail_name {
                return None;
            }
            let span = definition.name.source_span();
            let file = sources.get(span.source_id)?;
            if !sources.source_is_selected(span.source_id)
                || file.dependency_scope != source_provenance::DependencyScope::Product
            {
                return None;
            }
            let symbol = resolved.item_symbol(dense_index, handle)?;
            Some((symbol, definition.name.as_str(syntax).to_owned()))
        });
    match (matches.next(), matches.next()) {
        (Some(found), None) => Some(found),
        _ => None,
    }
}

/// Side-table counterpart of [`admit`]: refuses unsupported wire compatibility
/// requests and admits `ServiceAudit` + `ServiceDescription` declarations directly
/// over frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
pub fn admit_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<SideTableAdmittedProductDeclarations, Vec<Diagnostic>> {
    if build_requests_any(
        declared,
        executed,
        &[BuildOperation::WireCompatibilityRequest],
    ) {
        return Err(vec![
            Diagnostic::error("no product route yet: Build product declaration admission")
                .with_refusal_kind(DriverRefusalKind::UnsupportedBuildOperation),
        ]);
    }
    let mut service_audits = Vec::new();
    for event in executed
        .iter()
        .filter(|event| event.request.operation == BuildOperation::ServiceAudit)
    {
        if activation.is_none() {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestActivationMissing,
                "service audit has no authoritative Build activation",
            ));
        }
        event.request.validate_shape().map_err(|reason| {
            refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [operand] = event.request.operands.as_ref() else {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "service audit requires one exact boundary trait operand",
            ));
        };
        let Some((symbol, _)) = find_unique_boundary_trait_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            &operand.path,
        ) else {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "service audit operand `{}` must name one visible boundary trait declaration",
                    operand.path
                ),
            ));
        };
        if !service_audits.contains(&symbol) {
            service_audits.push(symbol);
        }
    }
    let mut deferred_services = Vec::new();
    for request in declared
        .iter()
        .filter(|request| request.operation == BuildOperation::ServiceDescription)
    {
        request.validate_shape().map_err(|reason| {
            refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [operand] = request.operands.as_ref() else {
            return Err(refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "service description requires one exact boundary trait operand",
            ));
        };
        let Some((_, name)) = find_unique_boundary_trait_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            &operand.path,
        ) else {
            return Err(refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "service description operand `{}` must name one visible boundary trait declaration",
                    operand.path
                ),
            ));
        };
        if !deferred_services
            .iter()
            .any(|(path, _): &(String, Vec<String>)| path == &operand.path)
        {
            deferred_services.push((operand.path.clone(), vec![name]));
        }
    }
    Ok(SideTableAdmittedProductDeclarations {
        service_audits,
        deferred_services,
    })
}

#[derive(Default)]
pub struct AdmittedProductDeclarations {
    pub service_audits: Vec<SymbolHandle>,
    /// Each authored Product path a Build named with `Build::service` without
    /// being supplied its file, and the service and parent identities it resolves to.
    pub deferred_services: Vec<(String, Vec<String>)>,
    pub test_groups: Vec<TestGroupRegistration>,
}

/// `formations` pairs every authored service-audit and test-group request with
/// the Build machine that wrote it, so each executed event can be rejoined to
/// its exact source occurrence and author.
pub fn admit(
    typed: &TypedTrees,
    activation: Option<SymbolHandle>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    formations: &[(Arc<ProductDeclarationRequest>, SymbolHandle)],
) -> Result<AdmittedProductDeclarations, Vec<Diagnostic>> {
    if build_requests_any(
        declared,
        executed,
        &[BuildOperation::WireCompatibilityRequest],
    ) {
        return Err(vec![
            Diagnostic::error("no product route yet: Build product declaration admission")
                .with_refusal_kind(DriverRefusalKind::UnsupportedBuildOperation),
        ]);
    }
    let authored = declared
        .iter()
        .filter(|request| admitted_here(request.operation))
        .count();
    if authored != formations.len()
        || formations
            .iter()
            .any(|(request, _)| !admitted_here(request.operation))
    {
        return Err(vec![
            Diagnostic::error("Build declaration lost its original Build formations")
                .with_refusal_kind(DriverRefusalKind::BuildRequestOccurrenceMissing),
        ]);
    }
    let formations = AuthoredFormations::new(typed, formations)?;
    let service_audits = admit_service_audits(typed, activation, executed, &formations)?;
    let deferred_services = admit_deferred_services(typed, &formations)?;
    let test_groups = admit_test_groups(typed, activation, executed, &formations)?;
    Ok(AdmittedProductDeclarations {
        service_audits,
        deferred_services,
        test_groups,
    })
}

fn admitted_here(operation: BuildOperation) -> bool {
    matches!(
        operation,
        BuildOperation::ServiceAudit
            | BuildOperation::ServiceDescription
            | BuildOperation::TestGroupRegistration
    )
}

/// Each operation owns one contiguous range in source occurrence order.
/// Resolution tables use indices within that range, including for repeated events.
struct AuthoredFormations<'request> {
    rows: Vec<AuthoredFormation<'request>>,
}

struct AuthoredFormation<'request> {
    occurrence: (usize, usize, usize),
    author: SymbolHandle,
    request: &'request ProductDeclarationRequest,
}

impl<'request> AuthoredFormations<'request> {
    fn new(
        typed: &TypedTrees,
        formations: &'request [(Arc<ProductDeclarationRequest>, SymbolHandle)],
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut rows = Vec::with_capacity(formations.len());
        for (request, author) in formations {
            request.validate_shape().map_err(|reason| {
                refuse(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    reason,
                )
            })?;
            if !typed
                .symbols
                .symbol_is_in_dependency_scope(*author, source_provenance::DependencyScope::Build)
            {
                return Err(refuse(
                    request,
                    DriverRefusalKind::BuildRequestAuthorInvalid,
                    "Build declaration author is not Build source",
                ));
            }
            rows.push(AuthoredFormation {
                occurrence: occurrence(typed, request),
                author: *author,
                request,
            });
        }
        Ok(Self::from_rows(rows))
    }

    fn from_rows(mut rows: Vec<AuthoredFormation<'request>>) -> Self {
        rows.sort_unstable_by_key(|row| (row.request.operation as usize, row.occurrence));
        Self { rows }
    }

    fn of(&self, operation: BuildOperation) -> &[AuthoredFormation<'request>] {
        let start = self
            .rows
            .partition_point(|row| (row.request.operation as usize) < operation as usize);
        let remaining = &self.rows[start..];
        let count = remaining.partition_point(|row| row.request.operation == operation);
        &remaining[..count]
    }
}

/// The authored formation index an executed event ran, refused unless the event
/// came from the exact root Build activation and rejoins one source
/// occurrence written by the same Build machine.
fn executed_index(
    formations: &[AuthoredFormation<'_>],
    typed: &TypedTrees,
    authors: &ProductRequestAuthors<'_>,
    activation: Option<SymbolHandle>,
    event: &ExecutedProductSelection,
    what: &str,
) -> Result<usize, Vec<Diagnostic>> {
    let request = &event.request;
    if activation.is_none_or(|machine| {
        typed.machine_by_symbol(machine).is_none()
            || !typed
                .symbols
                .symbol_is_in_dependency_scope(machine, source_provenance::DependencyScope::Build)
    }) || event.target.is_some()
        || event.composition.is_some()
    {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestActivationMissing,
            format!("{what} has no exact root Build activation"),
        ));
    }
    let author = authors
        .resolve(event.selecting_machine.ok_or_else(|| {
            refuse(
                request,
                DriverRefusalKind::BuildRequestAuthorInvalid,
                format!("{what} lost its original Build author"),
            )
        })?)
        .map_err(|reason| {
            refuse(
                request,
                DriverRefusalKind::BuildRequestAuthorInvalid,
                reason,
            )
        })?;
    let key = occurrence(typed, request);
    let start = formations.partition_point(|row| row.occurrence < key);
    formations[start..]
        .iter()
        .enumerate()
        .take_while(|(_, row)| row.occurrence == key)
        .find_map(|(offset, row)| {
            (row.author == author && typed.same_product_request_source(row.request, request))
                .then_some(start + offset)
        })
        .ok_or_else(|| {
            refuse(
                request,
                DriverRefusalKind::BuildRequestOccurrenceMissing,
                format!("executed {what} has no matching source occurrence"),
            )
        })
}

fn admit_service_audits(
    typed: &TypedTrees,
    activation: Option<SymbolHandle>,
    executed: &[ExecutedProductSelection],
    formations: &AuthoredFormations<'_>,
) -> Result<Vec<SymbolHandle>, Vec<Diagnostic>> {
    let operation = BuildOperation::ServiceAudit;
    let formations = formations.of(operation);
    let audits = executed
        .iter()
        .filter(|event| event.request.operation == operation);
    let audit_count = audits.clone().count();
    if formations.is_empty() && audit_count == 0 {
        return Ok(Vec::new());
    }
    let declarations = ProductDeclarationLookup::new(typed, &[ProductOperandRole::BoundarySubject]);
    // Check even unexecuted requests and resolve repeated events just once.
    let mut resolved_services = Vec::with_capacity(formations.len());
    for formation in formations {
        resolved_services.push(audit_service(typed, &declarations, formation.request)?);
    }
    let authors = ProductRequestAuthors::new(typed);
    let mut services = Vec::with_capacity(audit_count);
    for event in audits {
        let formation_index = executed_index(
            formations,
            typed,
            &authors,
            activation,
            event,
            "service audit",
        )?;
        services.push(resolved_services[formation_index]);
    }
    services.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
    services.dedup();
    for &symbol in &services {
        crate::source_symbols::retain_declaration(&typed.symbols, symbol).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid),
            ]
        })?;
    }
    Ok(services)
}

// Reuse both buffers across authored paths. Reach IDs can include sparse
// derived IDs, so keep just the discovered handles in sorted order.
#[derive(Default)]
struct ServiceClosure {
    pending: Vec<ServiceReachId>,
    reached: Vec<ServiceReachId>,
}

impl ServiceClosure {
    fn collect(&mut self, typed: &TypedTrees, root: ServiceReachId) -> Option<&[ServiceReachId]> {
        self.pending.clear();
        self.reached.clear();
        self.pending.push(root);
        self.reached.push(root);
        while let Some(id) = self.pending.pop() {
            let service = typed.service_reaches.definition(id)?;
            for &parent in &service.parents {
                if let Err(position) = self.reached.binary_search(&parent) {
                    self.reached.insert(position, parent);
                    self.pending.push(parent);
                }
            }
        }
        Some(&self.reached)
    }
}

/// A Build that was not supplied a dependency's file names that dependency's
/// service as a Product declaration. Every such authored reference resolves
/// here, once the product's dependencies are admitted, to one exact boundary
/// service; the dependency ceilings then use its application identity.
fn admit_deferred_services(
    typed: &TypedTrees,
    formations: &AuthoredFormations<'_>,
) -> Result<Vec<(String, Vec<String>)>, Vec<Diagnostic>> {
    let formations = formations.of(BuildOperation::ServiceDescription);
    if formations.is_empty() {
        return Ok(Vec::new());
    }
    let declarations = ProductDeclarationLookup::new(typed, &[ProductOperandRole::BoundarySubject]);
    let mut resolved = Vec::<(String, Vec<String>)>::new();
    let mut closure = ServiceClosure::default();
    for formation in formations {
        let request = formation.request;
        let symbol = audit_service(typed, &declarations, request)?;
        // As for a supplied service, the ceiling admits the service and its
        // normalized parents.
        let Some(root) = typed.service_reaches.id_for_symbol(symbol) else {
            return Err(refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "Build service names no checked boundary service",
            ));
        };
        let missing_identity = || {
            refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "Build service lacks a portable application identity",
            )
        };
        let services = closure.collect(typed, root).ok_or_else(missing_identity)?;
        let mut identities = Vec::with_capacity(services.len());
        for &id in services {
            identities.push(
                typed
                    .service_reach_application_identity(id)
                    .ok_or_else(missing_identity)?,
            );
        }
        identities.sort_unstable();
        identities.dedup();
        let path = request.operands[0].path.as_str();
        match resolved.iter().find(|(prior, _)| prior.as_str() == path) {
            Some((_, prior)) if *prior != identities => {
                return Err(refuse(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    format!("Build service `{path}` names different services in one Build"),
                ));
            }
            Some(_) => {}
            None => resolved.push((path.to_owned(), identities)),
        }
    }
    Ok(resolved)
}

/// Resolve every authored group, then retain the exact registrations reached by Build.
fn admit_test_groups(
    typed: &TypedTrees,
    activation: Option<SymbolHandle>,
    executed: &[ExecutedProductSelection],
    formations: &AuthoredFormations<'_>,
) -> Result<Vec<TestGroupRegistration>, Vec<Diagnostic>> {
    let operation = BuildOperation::TestGroupRegistration;
    let formations = formations.of(operation);
    let events = executed
        .iter()
        .filter(|event| event.request.operation == operation);
    let group_count = events.clone().count();
    if formations.is_empty() && group_count == 0 {
        return Ok(Vec::new());
    }
    let roles: &[_] = if formations
        .iter()
        .any(|formation| formation.request.operands.len() == 2)
    {
        &[
            ProductOperandRole::TestRequirement,
            ProductOperandRole::CheckedMachine,
        ]
    } else {
        &[ProductOperandRole::TestRequirement]
    };
    let declarations = ProductDeclarationLookup::new(typed, roles);
    let mut resolved_groups = Vec::with_capacity(formations.len());
    for formation in formations {
        resolved_groups.push(test_group_operands(
            typed,
            &declarations,
            formation.request,
        )?);
    }
    let authors = ProductRequestAuthors::new(typed);
    let mut groups = Vec::<TestGroupRegistration>::with_capacity(group_count);
    for (ordinal, event) in events.enumerate() {
        let formation_index =
            executed_index(formations, typed, &authors, activation, event, "test group")?;
        let formation = &formations[formation_index];
        let request = formation.request;
        let (requirement, adapter) = resolved_groups[formation_index];
        let operand = &event.request.operands[0];
        let closed_requirement = if operand.application.is_some() {
            let application = typed
                .prepared_product_operand(
                    operand,
                    event.static_environment.as_deref(),
                    formation.author,
                    ProductOperandRole::TestRequirement,
                )
                .ok_or_else(|| {
                    refuse(
                        request,
                        DriverRefusalKind::BuildRequestOperandInvalid,
                        "test group lost its prepared trait application",
                    )
                })?;
            let closed = typed
                .product_requirement_application(application)
                .map_err(|why| {
                    refuse(request, DriverRefusalKind::BuildRequestOperandInvalid, why)
                })?;
            if closed.template != requirement {
                return Err(refuse(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    "test group application belongs to another requirement",
                ));
            }
            Some(closed.signature.symbol)
        } else {
            None
        };
        if groups.iter().any(|group| {
            group.requirement == requirement && group.closed_requirement == closed_requirement
        }) {
            return Err(refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "test group registration repeats the same requirement",
            ));
        }
        let rejoined_span = typed.symbols.rejoin_product_occurrence(request.source_span);
        groups.push(TestGroupRegistration {
            configuration: event.test_group.clone().ok_or_else(|| {
                refuse(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    "test group registration lost its evaluated configuration",
                )
            })?,
            requirement,
            closed_requirement,
            adapter,
            selecting_machine: formation.author,
            source_span: rejoined_span,
            origin: super::declaration_lookup::capture_build_selection_origin(
                &typed.symbols,
                activation.ok_or_else(|| {
                    refuse(
                        request,
                        DriverRefusalKind::BuildRequestActivationMissing,
                        "test group lost its Build activation",
                    )
                })?,
                formation.author,
                rejoined_span,
                Some(u64::try_from(ordinal).map_err(|_| {
                    refuse(
                        request,
                        DriverRefusalKind::BuildRequestOperandInvalid,
                        "test group event ordinal exceeds u64",
                    )
                })?),
            )
            .map_err(|why| refuse(request, DriverRefusalKind::BuildRequestOperandInvalid, why))?,
        });
    }
    Ok(groups)
}

fn test_group_operands(
    typed: &TypedTrees,
    declarations: &ProductDeclarationLookup<'_>,
    request: &ProductDeclarationRequest,
) -> Result<(SymbolHandle, Option<SymbolHandle>), Vec<Diagnostic>> {
    let (operand, adapter) = match request.operands.as_ref() {
        [requirement] => (requirement, None),
        [requirement, adapter] => (requirement, Some(adapter)),
        _ => {
            return Err(refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "test group registration requires a requirement and an optional adapter machine",
            ));
        }
    };
    let Some(requirement) = declarations.resolve(
        &operand.path,
        operand.source_span,
        ProductOperandRole::TestRequirement,
    ) else {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "test group operand `{}` must name one visible requirement of a non-boundary trait",
                operand.path
            ),
        ));
    };
    if operand.application.is_none()
        && typed
            .trait_machine_signature(requirement)
            .is_some_and(|(owner, signature)| {
                !owner.type_parameters.is_empty()
                    || !owner.lifetime_parameters.is_empty()
                    || !signature.type_parameters.is_empty()
                    || !signature.lifetime_parameters.is_empty()
            })
    {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            "a test group must name its complete concrete trait requirement application",
        ));
    }
    let adapter = adapter
        .map(|operand| {
            if operand.application.is_none()
                && let Some(machine) = declarations.resolve(
                    &operand.path,
                    operand.source_span,
                    ProductOperandRole::CheckedMachine,
                )
            {
                return Ok(machine);
            }
            Err(refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "test group operand `{}` must name one visible adapter machine with a body",
                    operand.path
                ),
            ))
        })
        .transpose()?;
    Ok((requirement, adapter))
}

fn audit_service(
    typed: &TypedTrees,
    declarations: &ProductDeclarationLookup<'_>,
    request: &ProductDeclarationRequest,
) -> Result<SymbolHandle, Vec<Diagnostic>> {
    request.validate_shape().map_err(|reason| {
        refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            reason,
        )
    })?;
    let [operand] = request.operands.as_ref() else {
        return Err(refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            "service audit has no single declaration operand",
        ));
    };
    let service = if operand.application.is_none() {
        declarations
            .resolve(
                &operand.path,
                operand.source_span,
                ProductOperandRole::BoundarySubject,
            )
            .filter(|symbol| {
                typed
                    .trait_definition_by_symbol(*symbol)
                    .is_some_and(|declaration| {
                        declaration.is_boundary
                            && declaration.lifetime_parameters.is_empty()
                            && typed.trait_type_parameters(declaration).is_empty()
                    })
            })
    } else {
        None
    };
    service.ok_or_else(|| {
        refuse(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "service audit operand `{}` must name one visible boundary trait declaration",
                operand.path
            ),
        )
    })
}

fn occurrence(typed: &TypedTrees, request: &ProductDeclarationRequest) -> (usize, usize, usize) {
    let span = typed.symbols.rejoin_product_occurrence(request.source_span);
    (span.source_id.0, span.span.start, span.span.end)
}

fn refuse(
    request: &ProductDeclarationRequest,
    kind: DriverRefusalKind,
    reason: impl Into<String>,
) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(kind)
            .with_source_span(request.source_span),
    ]
}

fn build_requests_any(
    declared: &[std::sync::Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    operations: &[BuildOperation],
) -> bool {
    declared
        .iter()
        .any(|request| operations.contains(&request.operation))
        || executed
            .iter()
            .any(|event| operations.contains(&event.request.operation))
}

#[cfg(test)]
mod tests {
    use super::admit;
    use crate::declaration_selection::{BuildOperation, ProductDeclarationRequest};
    use std::sync::Arc;

    #[test]
    fn each_operation_owns_a_dense_occurrence_ordered_slice() {
        use super::{AuthoredFormation, AuthoredFormations};
        use BuildOperation::{ServiceAudit, ServiceDescription, TestGroupRegistration};

        let requests = [TestGroupRegistration, ServiceAudit, ServiceDescription].map(|operation| {
            ProductDeclarationRequest {
                source_span: source_text::SourceSpan::default(),
                operation,
                operands: Box::new([]),
            }
        });
        let rows = (0..20)
            .rev()
            .flat_map(|index| {
                requests.iter().map(move |request| AuthoredFormation {
                    occurrence: (0, index, index + 1),
                    author: symbols::SymbolHandle::from_parts(1, 1),
                    request,
                })
            })
            .collect();
        let formations = AuthoredFormations::from_rows(rows);
        for request in &requests {
            let selected = formations.of(request.operation);
            assert_eq!(selected.len(), 20);
            for (index, row) in selected.iter().enumerate() {
                assert_eq!(row.occurrence, (0, index, index + 1));
                assert_eq!(row.request.operation, request.operation);
            }
        }
        assert!(formations.of(BuildOperation::ServiceExclusion).is_empty());
    }

    #[test]
    fn deferred_service_closure_visits_shared_parents_once_and_resets_between_roots() {
        let mut typed = crate::source_state::TypedTrees::default();
        let table = &mut typed.service_reaches;
        let mut nodes = (1..=40)
            .map(|index| {
                table.intern(
                    symbols::SymbolHandle::from_parts(index, 1),
                    &format!("S{index}"),
                )
            })
            .collect::<Vec<_>>();
        let derived = table.push_derived(table.definition(nodes[39]).unwrap().clone());
        nodes.push(derived);
        table.set_parents(nodes[0], nodes[1..].to_vec());
        for &node in &nodes[1..40] {
            table.set_parents(node, vec![nodes[0], derived]);
        }

        let mut closure = super::ServiceClosure::default();
        assert_eq!(closure.collect(&typed, nodes[0]).unwrap(), nodes.as_slice());
        assert_eq!(closure.collect(&typed, derived).unwrap(), &[derived]);

        typed
            .service_reaches
            .set_parents(derived, vec![semantic_vocabulary::ServiceReachId::NULL]);
        assert!(closure.collect(&typed, derived).is_none());
    }

    // The Product route has no wire compatibility checking yet, so Build's
    // `require_wire_compatibility` request is refused here instead of being
    // dropped on the way to preparation.
    #[test]
    fn a_wire_compatibility_request_is_refused() {
        let request = Arc::new(ProductDeclarationRequest {
            source_span: source_text::SourceSpan::default(),
            operation: BuildOperation::WireCompatibilityRequest,
            operands: Box::new([]),
        });
        let Err(refusal) = admit(
            &crate::source_state::TypedTrees::default(),
            None,
            &[request],
            &[],
            &[],
        ) else {
            panic!("a wire compatibility request must not be admitted");
        };
        assert_eq!(
            refusal[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                diagnostics::DriverRefusalKind::UnsupportedBuildOperation
            )),
            "{refusal:?}"
        );
    }

    #[test]
    fn mismatched_formation_count_is_refused() {
        let request = Arc::new(ProductDeclarationRequest {
            source_span: source_text::SourceSpan::default(),
            operation: BuildOperation::ServiceAudit,
            operands: Box::new([]),
        });
        let Err(refusal) = admit(
            &crate::source_state::TypedTrees::default(),
            None,
            &[request],
            &[],
            &[],
        ) else {
            panic!("missing Build formation for authored service audit must be refused");
        };
        assert_eq!(
            refusal[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                diagnostics::DriverRefusalKind::BuildRequestOccurrenceMissing
            )),
            "{refusal:?}"
        );
    }
}
