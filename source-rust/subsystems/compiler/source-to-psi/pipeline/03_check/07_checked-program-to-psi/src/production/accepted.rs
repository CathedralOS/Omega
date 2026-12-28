// Prepares and publishes Stage 06 `CheckedProgram` values, extracts Build companions, and exposes `AcceptedTerminalSummary` for the `production` module.

use checked_program::CheckedProgram;
use diagnostics::Diagnostic;
use semantic_vocabulary::{MachineId, OperationId};
use std::sync::Arc;
use terminal_check_tables::program::{Elaboration, LoweredBuildSelectionCall};

fn canonicalize_unsafe_service_identities<Atom: Copy>(identities: &mut Vec<(Arc<str>, Atom)>) {
    if identities.len() > 1 {
        if !identities.is_sorted_by(|left, right| left.0 <= right.0) {
            identities.sort_by(|left, right| left.0.cmp(&right.0));
        }
        identities.dedup_by(|later, earlier| {
            if later.0 == earlier.0 {
                earlier.1 = later.1;
                true
            } else {
                false
            }
        });
    }
}

/// The checked module and the owned declarations, source locations and Build
/// operations needed to publish it. Dropping the source producer is safe here.
#[derive(Default)]
struct ExtractedBuildCompanions {
    bindings: Vec<crate::TerminalBuildBindingCall>,
    native_formations: Vec<crate::declaration_selection::NativeBindingFormation>,
    declarations: Vec<Arc<crate::declaration_selection::ProductDeclarationRequest>>,
    queries: Vec<crate::TerminalBuildQueryCall>,
    filesystem: Vec<crate::TerminalBuildFilesystemCall>,
}

fn map_build_binding_operation(
    method: language_core::build_protocol::SelectionProtocolOperation,
) -> Option<crate::TerminalBuildBindingOperation> {
    use crate::TerminalBuildBindingOperation as Action;
    use language_core::build_protocol::SelectionProtocolOperation as Selection;
    Some(match method {
        Selection::AwaitProvider => Action::AwaitProvider,
        Selection::DescribeService => Action::DescribeService,
        Selection::EnableUnsafe => Action::EnableUnsafe,
        Selection::Prepare => Action::Prepare,
        Selection::PrepareTests => Action::PrepareTests,
        Selection::Bind | Selection::BindDescription => Action::Bind,
        Selection::BindNative => Action::BindNative,
        Selection::ExportNative => Action::ExportNative,
        Selection::Select => Action::Select,
        Selection::RegisterTestGroup => Action::RegisterTestGroup,
        Selection::SelectProvider => Action::SelectProvider,
        Selection::SelectProviderOption => Action::SelectProviderOption,
        Selection::Exclude => Action::Exclude,
        Selection::DescribeParameter | Selection::DescribeField | Selection::DescribeCase => {
            // Description queries are diverted into `companions.queries` during
            // extraction and never enter the Build binding call list.
            return None;
        }
    })
}

/// Resolve exact sites without reordering emitted calls. Lowering can supply
/// rows in a different order. Keep the first row at a duplicate site.
struct SelectionSites<'a> {
    rows: &'a [LoweredBuildSelectionCall],
    order: Vec<usize>, // One-based offsets into rows, zero marks a vacant slot.
}

#[cfg(test)]
#[path = "selection_tests.rs"]
mod selection_tests;

impl<'a> SelectionSites<'a> {
    fn new(rows: &'a [LoweredBuildSelectionCall]) -> Self {
        if rows.is_empty() {
            return Self {
                rows,
                order: Vec::new(),
            };
        }
        // Store only offsets. Each row already owns its full site identity.
        let mut sites = Self {
            rows,
            order: vec![0; (rows.len() * 2).next_power_of_two()],
        };
        for (index, row) in rows.iter().enumerate() {
            let slot = sites.slot(row.machine, row.operation);
            if sites.order[slot] == 0 {
                sites.order[slot] = index + 1;
            }
        }
        sites
    }

    fn slot(&self, machine: MachineId, operation: OperationId) -> usize {
        use std::hash::BuildHasher;
        let hash = arena::BuildIndexHasher.hash_one((machine, operation));
        let mask = self.order.len() - 1;
        let mut slot = (hash ^ (hash >> 32)) as usize & mask;
        while let Some(index) = self.order[slot].checked_sub(1) {
            let row = &self.rows[index];
            if row.machine == machine && row.operation == operation {
                break;
            }
            slot = (slot + 1) & mask;
        }
        slot
    }

    fn get(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> Option<&'a LoweredBuildSelectionCall> {
        if self.rows.is_empty() {
            return None;
        }
        let index = self.order[self.slot(machine, operation)].checked_sub(1)?;
        Some(&self.rows[index])
    }
}

// Boundary identities can be sparse. Size this join by the installed Build
// rows, never by the greatest identity in the module.
#[derive(Default, Clone, Copy)]
struct BuildBoundary<'a> {
    request: Option<crate::TerminalBuildRequestOperation>,
    protocol: Option<(
        terminal_check_tables::program::BuildProtocolOperation,
        &'a terminal_psi::BoundaryMachineDeclaration,
    )>,
}

#[derive(Default)]
struct PublicationRows {
    requests: Vec<crate::TerminalBuildRequestCall>,
    companions: ExtractedBuildCompanions,
    provenance: psi_publication_records::TerminalMachineProvenance,
}

fn publication_rows(
    elaboration: &Elaboration,
    module: &terminal_psi::TerminalModule,
    kind: terminal_codec::TerminalPublication,
) -> Result<PublicationRows, Vec<Diagnostic>> {
    use semantic_vocabulary::InvocationSite;
    use terminal_check_tables::program::LoweredBuildSelection;

    use crate::build::shape::{NativeLocatorShapes, collect_shape};
    use crate::declaration_selection::{BuildOperation, BuildSelectionRequest};
    use terminal_check_tables::program::LoweredNativeLocator;
    let mut rows = PublicationRows::default();
    let PublicationRows {
        requests,
        companions,
        provenance,
    } = &mut rows;
    let request_rows = checked_request_boundaries(elaboration, module, kind)?;
    let protocols = &elaboration.build_protocol_boundaries;
    let selections = std::cell::OnceCell::new();
    let mut shapes = None;
    let mut shape = |id| {
        if shapes.is_none() {
            shapes = Some(NativeLocatorShapes::new(module).map_err(|error| vec![error])?);
        }
        collect_shape(module, id, shapes.as_mut().expect("initialized above"))
            .map_err(|error| vec![error])
    };
    let refuse = |detail: String| {
        vec![
            Diagnostic::error(detail)
                .with_refusal_kind(diagnostics::PublicationRefusalKind::BuildCompanionRefused),
        ]
    };

    requests.reserve(request_rows.len());
    let mut boundaries = arena::DirectProbeTable::<u64, BuildBoundary>::with_capacity(
        request_rows.len() + protocols.len(),
    );
    for &(boundary, action) in request_rows {
        boundaries.insert(
            boundary.get(),
            BuildBoundary {
                request: Some(action),
                protocol: None,
            },
        );
    }
    for &(boundary, protocol) in protocols {
        let mut row = boundaries.get(boundary.get()).unwrap_or_default();
        let declaration = module
            .boundary_machine(boundary)
            .ok_or_else(|| refuse("Build operation lost its checked boundary".into()))?;
        if row.protocol.replace((protocol, declaration)).is_some() {
            return Err(refuse("duplicate Build protocol boundary".into()));
        }
        boundaries.insert(boundary.get(), row);
    }

    // for_root copies existing names. Establish callers before adding names.
    if let Some(semantic_vocabulary::TargetMachineCallable::Machine(entry)) = module.entry {
        *provenance = provenance.for_root(module, entry, None);
    }
    for machine in &module.machines {
        let name = elaboration.names.get(machine.id).ok_or_else(|| {
            vec![
                Diagnostic::error(
                    "no product route yet: accepted machine lost its source name correspondence",
                )
                .with_refusal_kind(diagnostics::PublicationRefusalKind::AcceptedPublicationFailed),
            ]
        })?;
        // The saved name carries no source span: a span's `SourceId` is
        // the capture number this invocation gave the file, which means
        // nothing to a reader of the saved artifact and would make the
        // published bytes depend on the order the loader met the files.
        provenance.name(machine.id, name.machine.clone(), None);
        if boundaries.is_empty() {
            continue;
        }
        for invocation in machine.boundary_invocations() {
            let boundary = invocation.boundary;
            let Some(row) = boundaries.get(boundary.get()) else {
                continue;
            };
            let InvocationSite::Operation(operation) = invocation.site else {
                let message = if row.request.is_some() {
                    "Build request requires an ordinary boundary call"
                } else {
                    "a Build host request has no ordinary boundary operation"
                };
                return Err(refuse(message.into()));
            };
            let site = crate::BuildCallSite {
                machine: machine.id,
                operation,
                boundary,
            };
            if let Some(action) = row.request {
                requests.push(crate::TerminalBuildRequestCall { site, action });
            }
            let Some((protocol, decl)) = row.protocol else {
                continue;
            };
            use language_core::build_protocol::SelectionProtocolOperation as Selection;
            use terminal_check_tables::program::BuildProtocolOperation;
            match protocol {
                BuildProtocolOperation::Filesystem(action) => {
                    companions
                        .filesystem
                        .push(crate::TerminalBuildFilesystemCall { site, action });
                }
                BuildProtocolOperation::Query(action) => {
                    let occurrence = elaboration
                        .sources
                        .get(site.machine)
                        .and_then(|sources| sources.operations.get(site.operation))
                        .and_then(|origin| origin.span())
                        .unwrap_or_default();
                    companions.queries.push(crate::TerminalBuildQueryCall {
                        site,
                        action,
                        occurrence,
                        request: None,
                        selecting_machine: None,
                        static_environment: None,
                        result_shape: None,
                    });
                }
                BuildProtocolOperation::Selection(method) => {
                    let lowered = selections
                        .get_or_init(|| SelectionSites::new(&elaboration.build_selection_calls))
                        .get(site.machine, site.operation)
                        .ok_or_else(|| {
                            refuse("a Build selection call carries no designated operands".into())
                        })?;
                    let mut selecting_machine = None;
                    let mut operand = None;
                    let request = match &lowered.selection {
                        LoweredBuildSelection::Description {
                            operation,
                            boundary: selected,
                            source_span,
                            selecting_machine,
                            operand_span,
                            path,
                            operand: description_operand,
                        } => {
                            use crate::TerminalBuildQueryOperation as Query;
                            use crate::declaration_selection::{
                                BuildOperation, ProductDeclarationOperand,
                                ProductDeclarationRequest,
                            };
                            let action = match operation {
                                BuildOperation::ParameterDescription => Query::Parameter,
                                BuildOperation::FieldDescription => Query::Field,
                                BuildOperation::CaseDescription => Query::Case,
                                BuildOperation::ProviderReadiness
                                | BuildOperation::ProviderSelection
                                | BuildOperation::RepresentationSelection
                                | BuildOperation::ServiceExclusion
                                | BuildOperation::ServiceAudit
                                | BuildOperation::OptimizationSelection
                                | BuildOperation::OptimizationReportRequest
                                | BuildOperation::BoundaryAcceptance
                                | BuildOperation::WireCompatibilityRequest
                                | BuildOperation::LogWriteLine
                                | BuildOperation::NativeBinding
                                | BuildOperation::NativeExport
                                | BuildOperation::TestGroupRegistration
                                | BuildOperation::ServiceDescription
                                | BuildOperation::EnableUnsafe
                                | BuildOperation::ProviderExport => {
                                    return Err(refuse(
                                        "invalid Build description operation".into(),
                                    ));
                                }
                            };
                            let origin = elaboration
                                .sources
                                .get(site.machine)
                                .and_then(|sources| sources.operations.get(site.operation))
                                .and_then(|origin| origin.span());
                            if *selected != boundary
                                || !operation.product_recording_operation().is_some_and(
                                    |(protocol, count)| count == 0 && protocol == method,
                                )
                                || origin != Some(*source_span)
                                || !invocation.arguments.is_empty()
                                || !invocation.structural_arguments.is_empty()
                            {
                                return Err(refuse(
                                    "Build description changed its checked call site".into(),
                                ));
                            }
                            let published_operand =
                                if let Some(lowered_operand) = description_operand {
                                    let mut published =
                                        crate::build::operands::publish(lowered_operand)
                                            .map_err(refuse)?;
                                    published.source_span = *operand_span;
                                    published
                                } else {
                                    ProductDeclarationOperand {
                                        path: path.clone(),
                                        source_span: *operand_span,
                                        application: None,
                                    }
                                };
                            let request = Arc::new(ProductDeclarationRequest {
                                operation: *operation,
                                source_span: *source_span,
                                operands: Arc::from([published_operand]),
                            });
                            let shape = super::shape::declaration_query_shape(module, decl)?;
                            companions.queries.push(crate::TerminalBuildQueryCall {
                                site,
                                action,
                                occurrence: *source_span,
                                request: Some(request),
                                selecting_machine: Some(*selecting_machine),
                                static_environment: None,
                                result_shape: Some(shape),
                            });
                            continue;
                        }
                        LoweredBuildSelection::Exclusion {
                            source_span,
                            selecting_machine: author,
                            vocabulary,
                        } => {
                            use crate::declaration_selection::{
                                EnumExclusionRequest, ExclusionVocabulary,
                            };
                            use terminal_check_tables::program::LoweredExclusionVocabulary;
                            if !matches!(method, Selection::Prepare | Selection::Exclude) {
                                return Err(refuse(
                                    "Build boundary disagrees with its exclusion".into(),
                                ));
                            }
                            selecting_machine = Some(*author);
                            BuildSelectionRequest::Exclusion(EnumExclusionRequest {
                                source_span: *source_span,
                                vocabulary: match vocabulary {
                                    LoweredExclusionVocabulary::CrashCause => {
                                        ExclusionVocabulary::CrashCause
                                    }
                                    LoweredExclusionVocabulary::PhysicalAuthorityClass => {
                                        ExclusionVocabulary::PhysicalAuthorityClass
                                    }
                                },
                            })
                        }
                        LoweredBuildSelection::Declaration {
                            source_span,
                            operation,
                            operands,
                            selecting_machine: author,
                            native_author,
                            readiness_service,
                            locator,
                        } => {
                            let request =
                                Arc::new(crate::declaration_selection::ProductDeclarationRequest {
                                    source_span: *source_span,
                                    operation: *operation,
                                    operands: operands
                                        .iter()
                                        .map(crate::build::operands::publish)
                                        .collect::<Result<Arc<[_]>, _>>()
                                        .map_err(&refuse)?,
                                });
                            request.validate_shape().map_err(&refuse)?;
                            selecting_machine = Some(*author);
                            match (operation, method, locator) {
                                (
                                    BuildOperation::TestGroupRegistration,
                                    Selection::PrepareTests | Selection::RegisterTestGroup,
                                    None,
                                )
                                | (
                                    BuildOperation::ProviderReadiness,
                                    Selection::Prepare | Selection::AwaitProvider,
                                    None,
                                )
                                | (
                                    BuildOperation::ProviderExport,
                                    Selection::Prepare
                                    | Selection::Select
                                    | Selection::SelectProvider,
                                    None,
                                ) => {}
                                (
                                    BuildOperation::ProviderSelection,
                                    Selection::SelectProvider,
                                    None,
                                ) if let [parameter] = decl.structural_parameters.as_slice()
                                    && parameter.access
                                        == terminal_psi::StructuralAccess::MutableBorrow =>
                                {
                                    // Stage 05 admits only the installed settings loan here.
                                    // The host authenticates its backing against the issuing registration.
                                    operand = Some(crate::TerminalBuildBindingOperand::TestGroup {
                                        referent: parameter.structural_type,
                                    });
                                }
                                (
                                    BuildOperation::ProviderSelection,
                                    Selection::SelectProvider | Selection::SelectProviderOption,
                                    None,
                                ) if !decl.structural_parameters.is_empty()
                                    || method == Selection::SelectProviderOption =>
                                {
                                    use crate::ProviderSelectionOption::Mode;
                                    use semantic_vocabulary::source_selections::CompositionMode;
                                    let [parameter] = decl.structural_parameters.as_slice() else {
                                        return Err(refuse(
                                            "provider selection needs a composition option".into(),
                                        ));
                                    };
                                    let structural_type = parameter.structural_type;
                                    let option = shape(structural_type)?;
                                    let crate::TerminalBuildValueShape::Sum { cases } =
                                        option.as_ref()
                                    else {
                                        return Err(refuse(
                                            "composition option must be a sum".into(),
                                        ));
                                    };
                                    let [fused, independent] = cases.as_slice() else {
                                        return Err(refuse(
                                            "unexpected composition case count".into(),
                                        ));
                                    };
                                    if parameter.access != terminal_psi::StructuralAccess::Owned
                                        || !fused.fields.is_empty()
                                        || !independent.fields.is_empty()
                                        || fused.id == independent.id
                                    {
                                        return Err(refuse("invalid composition option".into()));
                                    }
                                    operand =
                                        Some(crate::TerminalBuildBindingOperand::ProviderOption {
                                            structural_type,
                                            cases: vec![
                                                (fused.id, Mode(CompositionMode::Fused)),
                                                (
                                                    independent.id,
                                                    Mode(CompositionMode::Independent),
                                                ),
                                            ],
                                        });
                                }
                                (
                                    BuildOperation::RepresentationSelection
                                    | BuildOperation::ServiceExclusion
                                    | BuildOperation::ServiceAudit
                                    | BuildOperation::BoundaryAcceptance,
                                    Selection::Prepare | Selection::Select,
                                    None,
                                )
                                | (
                                    BuildOperation::ProviderSelection,
                                    Selection::Prepare
                                    | Selection::Select
                                    | Selection::SelectProvider,
                                    None,
                                )
                                | (
                                    BuildOperation::NativeBinding | BuildOperation::NativeExport,
                                    Selection::Prepare,
                                    Some(_),
                                ) => {}
                                (
                                    BuildOperation::NativeBinding,
                                    Selection::BindNative,
                                    Some(
                                        kind @ (LoweredNativeLocator::ForeignBinding(_)
                                        | LoweredNativeLocator::FunctionFieldBinding),
                                    ),
                                )
                                | (
                                    BuildOperation::NativeExport,
                                    Selection::ExportNative,
                                    Some(kind @ LoweredNativeLocator::ForeignExport(_)),
                                ) => {
                                    let [parameter] = decl.structural_parameters.as_slice() else {
                                        return Err(refuse(
                                            "native binding needs exactly one structural locator"
                                                .into(),
                                        ));
                                    };
                                    if parameter.access != terminal_psi::StructuralAccess::Owned {
                                        return Err(refuse(
                                            "native binding needs an owned locator".into(),
                                        ));
                                    }
                                    operand = Some(crate::TerminalBuildBindingOperand::NativeLocator(crate::TerminalBuildNativeLocator {
                                        structural_type: parameter.structural_type,
                                        kind: match kind {
                                            LoweredNativeLocator::ForeignExport(widths) => crate::TerminalBuildNativeLocatorKind::ForeignExport { widths: *widths },
                                            LoweredNativeLocator::ForeignBinding(widths) => crate::TerminalBuildNativeLocatorKind::ForeignBinding { widths: *widths },
                                            LoweredNativeLocator::FunctionFieldBinding => crate::TerminalBuildNativeLocatorKind::FunctionFieldBinding,
                                        },
                                        shape: shape(parameter.structural_type)?,
                                    }));
                                }
                                _ => {
                                    return Err(refuse(
                                        "Build boundary disagrees with its designated declaration"
                                            .into(),
                                    ));
                                }
                            }
                            if *operation == BuildOperation::NativeBinding
                                && method == Selection::BindNative
                            {
                                let metadata = native_author.as_ref().ok_or_else(|| {
                                    refuse("native formation lost its checked Build author".into())
                                })?;
                                let formation =
                                    crate::declaration_selection::NativeBindingFormation {
                                        request: Arc::clone(&request),
                                        author: *author,
                                        author_package: metadata.author_package,
                                        root_scope: metadata.root_scope,
                                        callable_identity: metadata.callable_identity.clone(),
                                        declaration_path: metadata.declaration_path.clone(),
                                        source_occurrence_digest: metadata.source_occurrence_digest,
                                        resolution_stratum: metadata.resolution_stratum,
                                    };
                                if let Some(previous) = companions
                                    .native_formations
                                    .iter()
                                    .find(|row| row.request == request)
                                {
                                    if previous != &formation {
                                        return Err(refuse(
                                            "conflicting native formation authors".into(),
                                        ));
                                    }
                                } else {
                                    companions.native_formations.push(formation);
                                }
                            }
                            if *operation == BuildOperation::ProviderReadiness {
                                let [_, backing_operand] = request.operands.as_ref() else {
                                    return Err(refuse(
                                        "Build provider readiness requires a requirement and a backing"
                                            .into(),
                                    ));
                                };
                                let service_id = readiness_service.ok_or_else(|| {
                                    refuse("provider readiness lost its resolved service".into())
                                })?;
                                let interfaces = &module.interfaces;
                                let service = interfaces
                                    .services
                                    .iter()
                                    .find(|service| service.id == service_id)
                                    .ok_or_else(|| {
                                        refuse(
                                            "provider readiness lost its service declaration"
                                                .into(),
                                        )
                                    })?;
                                let mut schemas = interfaces
                                    .service_schemas
                                    .iter()
                                    .filter(|schema| schema.application == service.identity);
                                let (Some(schema), None) = (schemas.next(), schemas.next()) else {
                                    return Err(refuse(
                                        "provider readiness requires one exact service schema"
                                            .into(),
                                    ));
                                };
                                let declaration = terminal_psi::NominalDeclarationIdentity::new(
                                    schema.declaration,
                                );
                                let application = schema.application;
                                let mut boundaries: Vec<_> = interfaces.boundary_machines.iter()
                                    .filter(|candidate| candidate.owning_service == Some(service_id)
                                        && candidate.role == terminal_psi::BoundaryDeclarationRole::Callable
                                        && candidate.kind == semantic_vocabulary::BoundaryRequirementKind::Trait
                                        && candidate.declaration.as_ref().is_some_and(|callable| {
                                            callable.execution == terminal_psi::CheckedBoundaryExecution::Provider
                                        }))
                                    .map(|candidate| candidate.id)
                                    .collect();
                                boundaries.sort_unstable();
                                boundaries.dedup();
                                BuildSelectionRequest::ProviderReadiness(
                                    crate::declaration_selection::ProviderReadinessRequest {
                                        source_span: *source_span,
                                        requirement: crate::TerminalBuildProviderRequirement {
                                            declaration,
                                            application,
                                            boundaries,
                                        },
                                        backing: backing_operand.clone(),
                                    },
                                )
                            } else {
                                if matches!(method, Selection::Prepare | Selection::PrepareTests) {
                                    companions.declarations.push(Arc::clone(&request));
                                }
                                BuildSelectionRequest::Declaration(request)
                            }
                        }
                        LoweredBuildSelection::Entry {
                            source_span,
                            slot,
                            implementation,
                            delegated,
                        } => crate::declaration_selection::BuildSelectionRequest::Entry(
                            crate::declaration_selection::RootBindingRequest {
                                source_span: *source_span,
                                slot: slot.clone(),
                                implementation: if *delegated {
                                    crate::declaration_selection::RootBindingOperand::Description
                                } else {
                                    crate::declaration_selection::RootBindingOperand::AuthoredPath(
                                        implementation.clone(),
                                    )
                                },
                            },
                        ),
                        LoweredBuildSelection::DescribeService {
                            source_span,
                            service_path,
                        } => {
                            let declaration_req = Arc::new(
                                crate::declaration_selection::ProductDeclarationRequest {
                                    source_span: *source_span,
                                    operation:
                                        crate::declaration_selection::BuildOperation::ServiceDescription,
                                    operands: Arc::from([
                                        crate::declaration_selection::ProductDeclarationOperand {
                                            path: service_path.clone(),
                                            source_span: *source_span,
                                            application: None,
                                        },
                                    ]),
                                },
                            );
                            if !companions
                                .declarations
                                .iter()
                                .any(|existing| existing == &declaration_req)
                            {
                                companions.declarations.push(Arc::clone(&declaration_req));
                            }
                            crate::declaration_selection::BuildSelectionRequest::Declaration(
                                declaration_req,
                            )
                        }
                        LoweredBuildSelection::EnableUnsafe { source_span, atom } => {
                            if !matches!(method, Selection::Prepare | Selection::EnableUnsafe) {
                                return Err(refuse(
                                    "Build boundary disagrees with its designated Unsafe selection"
                                        .into(),
                                ));
                            }
                            crate::declaration_selection::BuildSelectionRequest::Service {
                                source_span: *source_span,
                                operation:
                                    crate::declaration_selection::BuildServiceOperation::EnableUnsafe(
                                        *atom,
                                    ),
                                requirement: crate::TerminalBuildProviderRequirement {
                                    declaration: terminal_psi::NominalDeclarationIdentity::new(terminal_psi::TerminalIdentityIndex(0)),
                                    application: terminal_psi::TerminalIdentityIndex(0),
                                    boundaries: Vec::new(),
                                },
                            }
                        }
                    };
                    let action = map_build_binding_operation(method).ok_or_else(|| {
                        refuse(format!(
                            "unknown toolchain BuildBindingOperations operation `{method:?}`"
                        ))
                    })?;
                    companions.bindings.push(crate::TerminalBuildBindingCall {
                        site,
                        action,
                        request,
                        selecting_machine,
                        operand,
                        static_environment: None,
                    });
                }
                BuildProtocolOperation::Unknown => {
                    return Err(refuse("unknown installed Build operation".into()));
                }
            }
        }
    }
    Ok(rows)
}

pub struct PreparedTerminalPublication {
    kind: terminal_codec::TerminalPublication,
    module: checked_program::CheckedPublicationModule,
    build_requests: Vec<crate::TerminalBuildRequestCall>, // Module emission order; preserved for suspension-graph review.
    companions: ExtractedBuildCompanions,
    selections: Option<semantic_vocabulary::source_selections::SelectionQuestions>,
    provenance: psi_publication_records::TerminalMachineProvenance, // Machine names carry no `SourceId` spans so portable bytes stay load-order independent.
    calling_locations: Vec<(
        terminal_psi::TerminalIdentityIndex,
        psi_publication_records::CallingRelationshipLocation,
    )>,
}

/// Authenticate every declared request before joining it to emitted calls.
fn checked_request_boundaries<'a>(
    elaboration: &'a Elaboration,
    module: &terminal_psi::TerminalModule,
    kind: terminal_codec::TerminalPublication,
) -> Result<
    &'a [(
        semantic_vocabulary::BoundaryMachineId,
        crate::TerminalBuildRequestOperation,
    )],
    Vec<Diagnostic>,
> {
    use semantic_vocabulary::{BoundaryCompletion, BoundaryRequirementKind};
    use terminal_psi::{BoundaryDeclarationRole, CheckedBoundaryExecution};

    let boundaries = &elaboration.build_request_boundaries;
    if kind != terminal_codec::TerminalPublication::Invocation || boundaries.is_empty() {
        return Ok(&[]);
    }
    let refused = |message: &str| {
        vec![
            Diagnostic::error(message.to_owned())
                .with_refusal_kind(diagnostics::PublicationRefusalKind::BuildCompanionRefused),
        ]
    };
    if module.identities.invocation_scope().is_none() {
        return Err(refused(
            "Build requests require an invocation-scoped module",
        ));
    }
    let mut previous = None;
    for &(boundary, _) in boundaries {
        if previous.is_some_and(|prior| prior >= boundary) {
            return Err(refused(
                "Build request boundaries must be unique and ordered",
            ));
        }
        previous = Some(boundary);
        let Some(requirement) = module.boundary_machine(boundary) else {
            return Err(refused("Build request lost its checked boundary"));
        };
        if requirement.role != BoundaryDeclarationRole::Callable
            || requirement.kind != BoundaryRequirementKind::Trait
            || requirement.completion != BoundaryCompletion::NormalReturn
            || !requirement
                .declaration
                .as_ref()
                .is_some_and(|callable| callable.execution == CheckedBoundaryExecution::Provider)
        {
            return Err(refused(
                "Build request lost its callable protocol requirement",
            ));
        }
    }

    Ok(boundaries)
}

fn collect_build_transfers(
    module: &terminal_psi::TerminalModule,
    build_requests: &[crate::TerminalBuildRequestCall],
    companions: &ExtractedBuildCompanions,
) -> Vec<terminal_codec::BuildTransfer> {
    use terminal_codec::BuildTransfer;
    let mut transfers: Vec<_> = build_requests
        .iter()
        .filter(|call| call.action == crate::TerminalBuildRequestOperation::PrepareDependency)
        .map(|call| BuildTransfer::Wait(call.site))
        .chain(
            companions
                .bindings
                .iter()
                .filter(|call| call.action == crate::TerminalBuildBindingOperation::AwaitProvider)
                .map(|call| BuildTransfer::Wait(call.site)),
        )
        .collect();
    // A declared suspension ceiling need not be exercised. Keep the exact
    // synchronous request sites so the local host still has to own them.
    if transfers.is_empty()
        && let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry
        && module
            .machine(entry)
            .is_some_and(|body| body.published_may_suspend)
    {
        transfers.extend(
            build_requests
                .iter()
                .map(|call| BuildTransfer::Request(call.site)),
        );
    }
    transfers.sort_unstable_by_key(|transfer| {
        let site = transfer.site();
        (site.machine, site.operation, site.boundary)
    });
    transfers
}

fn collect_calling_locations(
    elaboration: &Elaboration,
) -> Vec<(
    terminal_psi::TerminalIdentityIndex,
    psi_publication_records::CallingRelationshipLocation,
)> {
    elaboration
        .calling_policy_requests
        .iter()
        .filter_map(|row| {
            let origin = row.origin.as_ref()?;
            Some((
                *row.request.declaration.as_ref().ok()?,
                psi_publication_records::CallingRelationshipLocation {
                    path: origin.path.as_ref().into(),
                    line: origin.line,
                    column: origin.column,
                },
            ))
        })
        .collect()
}

fn publication_failure(error: checked_program::PublicationError) -> Vec<Diagnostic> {
    use checked_program::PublicationError;
    let reason = match error {
        PublicationError::InstallationReachRefinement => {
            "an installation reach refinement cannot be executed".to_owned()
        }
        PublicationError::GenericCheckForm(detail) | PublicationError::Semantic(detail) => {
            detail.into_string()
        }
        PublicationError::Undeclared(machine, reason) => {
            format!("machine {} has no declaration: {reason}", machine.get())
        }
        PublicationError::Artifact(error) => error.to_string(),
        PublicationError::Seals(error) => format!("invalid proof seals: {error}"),
    };
    vec![
        Diagnostic::error(format!("cannot publish Psi: {reason}"))
            .with_refusal_kind(diagnostics::PublicationRefusalKind::AcceptedPublicationFailed),
    ]
}

/// Publish a checked program directly from Stage 06 without retaining
/// `FrozenTypedTrees`, `PreparedTypedTrees`, or any frontend AST tables.
pub fn publish_checked_program(
    closure: &CheckedProgram,
    kind: terminal_codec::TerminalPublication,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Result<crate::ProducedTerminalProgram, Vec<Diagnostic>> {
    PreparedTerminalPublication::from_checked_program(closure, kind)?.publish(timings)
}

impl PreparedTerminalPublication {
    /// Prepare publication solely from a Stage 06 `CheckedProgram` with zero
    /// frontend AST dependencies.
    pub fn from_checked_program(
        closure: &CheckedProgram,
        kind: terminal_codec::TerminalPublication,
    ) -> Result<Self, Vec<Diagnostic>> {
        let elaboration = closure.elaboration();
        let module_ref = closure.module();
        let PublicationRows {
            requests: build_requests,
            companions,
            provenance,
        } = publication_rows(elaboration, module_ref, kind)?;
        let transfers = collect_build_transfers(module_ref, &build_requests, &companions);
        let calling_locations = collect_calling_locations(elaboration);
        let prepared = if transfers.is_empty() {
            closure.prepare_publication()
        } else {
            closure.prepare_build_invocation(&transfers)
        };
        let module = prepared.map_err(publication_failure)?;
        Ok(Self {
            kind,
            module,
            build_requests,
            companions,
            selections: None,
            provenance,
            calling_locations,
        })
    }

    /// Validates and releases Stage 06 `CheckTables` before dependency
    /// admission and prepares unoptimized portable programs so
    /// `canonical_identity()` matches the final published identity.
    pub fn prepare_for_portable_admission(
        closure: &mut CheckedProgram,
    ) -> Result<bool, Vec<Diagnostic>> {
        closure
            .prepare_for_portable_admission()
            .map_err(publication_failure)
    }

    /// Zero-clone variant of [`Self::from_checked_program`] for sole owners:
    /// moves `elaboration.module` directly into publication when there are no
    /// Build transfer waits, returning the remaining `CheckedProgram` shell so
    /// downstream summaries can borrow the published `Arc<TerminalModule>`.
    pub fn from_checked_program_owned(
        closure: CheckedProgram,
        kind: terminal_codec::TerminalPublication,
        compact_remainder: bool,
        consumer: terminal_codec::PublicationUse,
    ) -> Result<(Self, CheckedProgram), Vec<Diagnostic>> {
        let (build_requests, companions, transfers, provenance, calling_locations) = {
            let elaboration = closure.elaboration();
            let module_ref = closure.module();
            let PublicationRows {
                requests: build_requests,
                companions,
                provenance,
            } = publication_rows(elaboration, module_ref, kind)?;
            let transfers = collect_build_transfers(module_ref, &build_requests, &companions);
            let calling_locations = collect_calling_locations(elaboration);
            (
                build_requests,
                companions,
                transfers,
                provenance,
                calling_locations,
            )
        };
        let (module, remainder) = if transfers.is_empty() {
            let (prepared, remainder) = closure
                .prepare_publication_owned(kind, compact_remainder, consumer)
                .map_err(publication_failure)?;
            (prepared, remainder)
        } else {
            let prepared = closure
                .prepare_build_invocation(&transfers)
                .map_err(publication_failure)?;
            (prepared, closure)
        };
        Ok((
            Self {
                kind,
                module,
                build_requests,
                companions,
                selections: None,
                provenance,
                calling_locations,
            },
            remainder,
        ))
    }

    pub fn uses_build_filesystem(&self) -> bool {
        !self.companions.filesystem.is_empty()
    }

    /// Attach authenticated source selection questions to this prepared
    /// publication so `into_portable_publication` issues `ProductSchemaCustody`
    /// for side-table entry contracts and calling policies without `TypedTrees`.
    pub fn with_selection_questions(
        mut self,
        questions: semantic_vocabulary::source_selections::SelectionQuestions,
    ) -> Self {
        {
            self.selections = Some(questions);
        }
        self
    }

    pub fn publish(
        self,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<crate::ProducedTerminalProgram, Vec<Diagnostic>> {
        let lowered_instructions = timings
            .is_enabled()
            .then(|| self.module.lowered_instruction_count());
        let (program, evidence, semantic_facts) = timings.record_result_counted(
            artifacts::compile_timings::source::PUBLISH,
            || {
                let published = match self.kind {
                    terminal_codec::TerminalPublication::Portable => {
                        self.module.publish().map(|publication| {
                            (
                                terminal_codec::TerminalProgramProduct::Portable(
                                    publication.artifact,
                                ),
                                publication.seals,
                                publication.semantic_facts,
                            )
                        })
                    }
                    terminal_codec::TerminalPublication::Invocation
                    | terminal_codec::TerminalPublication::LayoutPolicyInvocation => {
                        self.module.publish_invocation().map(|publication| {
                            (
                                terminal_codec::TerminalProgramProduct::Invocation(
                                    publication.artifact,
                                ),
                                publication.seals,
                                publication.semantic_facts,
                            )
                        })
                    }
                };
                published.map_err(publication_failure)
            },
            |result| {
                let input = lowered_instructions.unwrap_or(0);
                match result {
                    Ok((program, _, _)) => artifacts::compile_timings::BoundaryCounts::new(
                        input,
                        "lowered_instructions",
                        program.semantic_byte_count() as u64,
                        "psi_bytes",
                    ),
                    Err(_) => artifacts::compile_timings::BoundaryCounts::input(
                        input,
                        "lowered_instructions",
                    ),
                }
            },
        )?;
        let source_selections = self.selections.map(|questions| {
            Arc::new(crate::TerminalSourceSelections::new(
                program.view(),
                questions,
                Vec::new(),
                None,
            ))
        });
        let provenance = self.provenance;
        let companions = self.companions;
        let (build_bindings, build_requests, build_filesystem) = (
            crate::TerminalBuildBindings::new(
                program.view(),
                companions.bindings,
                companions.declarations,
                companions.queries,
                companions.native_formations,
            ),
            crate::TerminalBuildRequests::new(program.view(), self.build_requests),
            crate::TerminalBuildFilesystem::new(program.view(), companions.filesystem),
        );
        Ok(crate::ProducedTerminalProgram {
            program,
            evidence: Some(evidence),
            semantic_facts,
            build_bindings,
            build_requests,
            build_filesystem,
            provenance,
            calling_locations: self.calling_locations,
            exported_data: Vec::new(),
            exported_machines: Vec::new(),
            source_selections,
        })
    }
}

/// One boundary requirement an accepted module declares.
///
/// `boundary` is the callable the module declares for it, `requirement` the
/// source declaration of that callable and `slot` the boundary trait that
/// owns the requirement: the two declarations a provider selection can name.
/// `name` is the authored `Trait::requirement` spelling, for messages only.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclaredBoundaryRequirement {
    pub boundary: semantic_vocabulary::BoundaryMachineId,
    pub requirement: symbols::SymbolHandle,
    pub slot: symbols::SymbolHandle,
    pub(crate) application: Option<DeclaredRequirementApplication>,
    pub name: Arc<str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclaredRequirementApplication {
    pub template: symbols::SymbolHandle,
    pub receiving_trait: Arc<str>,
    pub callable: Arc<str>,
}

/// Source-free summary of one boundary requirement's owning slot, display name,
/// and optional closed trait application.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRequirementSourceSummary {
    pub slot: symbols::SymbolHandle,
    pub application: Option<DeclaredRequirementApplication>,
    pub name: Arc<str>,
}

/// Source context for resolving declared boundary requirements without walking
/// `FrozenTypedTrees` directly.
pub trait BoundaryRequirementSourceContext {
    fn describe_boundary_requirement(
        &self,
        symbol: symbols::SymbolHandle,
        boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str>;
}

impl<T: BoundaryRequirementSourceContext + ?Sized> BoundaryRequirementSourceContext
    for std::sync::Arc<T>
{
    fn describe_boundary_requirement(
        &self,
        symbol: symbols::SymbolHandle,
        boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str> {
        (**self).describe_boundary_requirement(symbol, boundary_owner)
    }
}

/// Fail-closed [`BoundaryRequirementSourceContext`] for source-free
/// publications that carry no boundary-requirement metadata.
#[derive(Debug, Default, Clone, Copy)]
pub struct SourceFreeBoundaryRequirementContext;

impl BoundaryRequirementSourceContext for SourceFreeBoundaryRequirementContext {
    fn describe_boundary_requirement(
        &self,
        _symbol: symbols::SymbolHandle,
        _boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str> {
        Err("boundary requirement metadata is unavailable in source-free context")
    }
}

/// Pre-populated [`BoundaryRequirementSourceContext`] backed by flat summaries
/// rather than `FrozenTypedTrees`.
#[derive(Debug, Default, Clone)]
pub struct StaticBoundaryRequirementContext {
    pub requirements: Vec<(symbols::SymbolHandle, BoundaryRequirementSourceSummary)>,
}

impl BoundaryRequirementSourceContext for StaticBoundaryRequirementContext {
    fn describe_boundary_requirement(
        &self,
        symbol: symbols::SymbolHandle,
        _boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str> {
        self.requirements
            .iter()
            .find(|(candidate, _)| *candidate == symbol)
            .map(|(_, summary)| summary.clone())
            .ok_or("lost the boundary trait that owns a requirement")
    }
}

/// Flat, AST-free declaration row for [`SideTableBoundaryRequirementContext`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableBoundaryRequirementEntry {
    pub symbol: symbols::SymbolHandle,
    pub is_top_level_requirement: bool,
    pub display_path: Arc<str>,
    pub declaring_owner: symbols::SymbolHandle,
    pub declaring_owner_is_boundary: bool,
    pub declaring_owner_name: Arc<str>,
    pub requirement_name: Arc<str>,
    pub application: Option<DeclaredRequirementApplication>,
}

/// Side-table [`BoundaryRequirementSourceContext`] enforcing boundary-trait
/// ownership and `boundary_owner` override rules without `FrozenTypedTrees`.
#[derive(Debug, Default, Clone)]
pub struct SideTableBoundaryRequirementContext {
    pub requirements: Vec<SideTableBoundaryRequirementEntry>,
    /// Flat `(trait_symbol, trait_name)` rows for boundary traits eligible as `boundary_owner`.
    pub boundary_traits: Vec<(symbols::SymbolHandle, Arc<str>)>,
}

impl BoundaryRequirementSourceContext for SideTableBoundaryRequirementContext {
    fn describe_boundary_requirement(
        &self,
        symbol: symbols::SymbolHandle,
        boundary_owner: Option<symbols::SymbolHandle>,
    ) -> Result<BoundaryRequirementSourceSummary, &'static str> {
        let entry = self
            .requirements
            .iter()
            .find(|candidate| candidate.symbol == symbol)
            .ok_or("lost the boundary trait that owns a requirement")?;
        if entry.is_top_level_requirement {
            return Ok(BoundaryRequirementSourceSummary {
                slot: entry.symbol,
                application: None,
                name: entry.display_path.clone(),
            });
        }
        let (slot_symbol, slot_name) = boundary_owner
            .and_then(|owner| {
                self.boundary_traits
                    .iter()
                    .find(|(candidate, _)| *candidate == owner)
                    .map(|(candidate, name)| (*candidate, name.as_ref()))
            })
            .or_else(|| {
                entry
                    .declaring_owner_is_boundary
                    .then_some((entry.declaring_owner, entry.declaring_owner_name.as_ref()))
            })
            .ok_or("lost the boundary trait that owns a requirement")?;
        if let Some(application) = &entry.application {
            if application.receiving_trait.is_empty() {
                return Err("lost the complete application of a boundary trait");
            }
            if application.callable.is_empty() {
                return Err("lost the complete application of a boundary requirement");
            }
        }
        Ok(BoundaryRequirementSourceSummary {
            slot: slot_symbol,
            application: entry.application.clone(),
            name: Arc::from(format!("{slot_name}::{}", entry.requirement_name)),
        })
    }
}

/// Resolve declared boundary requirements from an [`Elaboration`] via
/// [`BoundaryRequirementSourceContext`] without walking `FrozenTypedTrees`.
pub fn boundary_requirements_declared_with_context(
    source: &(impl BoundaryRequirementSourceContext + ?Sized),
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Result<Vec<DeclaredBoundaryRequirement>, Diagnostic> {
    boundary_requirements_declared_with_module(source, &elaboration.module, elaboration)
}

fn boundary_requirements_declared_with_module(
    source: &(impl BoundaryRequirementSourceContext + ?Sized),
    module: &terminal_psi::TerminalModule,
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Result<Vec<DeclaredBoundaryRequirement>, Diagnostic> {
    let lost = |detail: &str| {
        Diagnostic::error(format!(
            "cannot determine executable boundary supply: {detail}"
        ))
        .with_refusal_kind(diagnostics::PublicationRefusalKind::BoundarySupplyDeterminationFailed)
    };
    if module.interfaces.boundary_machines.len() != elaboration.boundaries.len() {
        return Err(lost(
            "differ from the requirements the module was lowered from",
        ));
    }
    let generated_accessors = crate::provider_supply::generated_accessor_boundaries(module);
    let mut declared = Vec::with_capacity(elaboration.boundaries.len());
    for (boundary, symbol) in elaboration.boundaries.iter() {
        let declaration = module
            .boundary_machine(boundary)
            .ok_or_else(|| lost("omit a requirement the module was lowered from"))?;
        if crate::provider_supply::is_direct_compiler_primitive(declaration)
            || generated_accessors.contains(boundary)
        {
            terminal_semantics::closed_conformances::validate_boundary_callable(
                module,
                declaration,
            )
            .map_err(|reason| {
                let identity = declaration
                    .declaration
                    .as_ref()
                    .and_then(|checked| module.identities.text(checked.source.semantic_declaration))
                    .unwrap_or("missing declaration identity");
                lost(&format!("{reason}: {identity}"))
            })?;
            continue;
        }
        let boundary_owner = elaboration.boundary_owners.get(boundary).copied();
        let summary = source
            .describe_boundary_requirement(*symbol, boundary_owner)
            .map_err(lost)?;
        declared.push(DeclaredBoundaryRequirement {
            boundary,
            requirement: *symbol,
            slot: summary.slot,
            application: summary.application,
            name: summary.name,
        });
    }
    Ok(declared)
}

/// Build [`DependencyCallOrigins`](semantic_vocabulary::dependency_reach::DependencyCallOrigins)
/// directly from Stage 05's pre-extracted [`SourceDependencyCallSummary`](lowered_source_publication::SourceDependencyCallSummary)
/// rows without reading `FrozenTypedTrees` expression or statement tables.
pub fn dependency_calls_from_summaries(
    summaries: &[lowered_source_publication::SourceDependencyCallSummary],
) -> semantic_vocabulary::dependency_reach::DependencyCallOrigins {
    use semantic_vocabulary::CallableInvocationSite;
    let entries = summaries
        .iter()
        .filter_map(|summary| {
            let origin = summary.origin.clone()?;
            Some((
                (
                    summary.machine,
                    CallableInvocationSite::Invocation(summary.site),
                ),
                origin,
            ))
        })
        .collect();
    semantic_vocabulary::dependency_reach::DependencyCallOrigins::from_entries(entries)
}

/// Flat source-free summary of one conformance candidate for Build provider
/// backing resolution without reading `FrozenTypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildBackingSummary {
    pub symbol: symbols::SymbolHandle,
    pub trait_symbol: symbols::SymbolHandle,
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub display_path: Arc<str>,
    pub is_public: bool,
    pub trait_is_boundary: bool,
    pub has_type_parameters: bool,
    pub has_lifetime_parameters: bool,
}

/// Source-free provider backing supply pair (`slot` boundary trait + `provider`
/// conformance symbol) decoupled from `typed_trees::source_state::trait_definition::Supply`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceFreeBuildBackingSupply {
    pub slot: symbols::SymbolHandle,
    pub provider: symbols::SymbolHandle,
}

/// Resolve the unique public closed boundary-trait implementation in `package`
/// matching `declaration_path` from flat [`BuildBackingSummary`] rows without
/// walking `FrozenTypedTrees`.
pub fn build_backing_supply_from_summaries(
    summaries: &[BuildBackingSummary],
    package: semantic_vocabulary::PackageKeyIdentity,
    declaration_path: &str,
) -> Result<SourceFreeBuildBackingSupply, Vec<Diagnostic>> {
    let refuse =
        |reason: &str| {
            vec![Diagnostic::error(reason).with_refusal_kind(
                diagnostics::PublicationRefusalKind::BuildProviderPublicationFailed,
            )]
        };
    let mut candidates = summaries.iter().filter(|summary| {
        summary.is_public
            && summary.package == Some(package)
            && summary.display_path.as_ref() == declaration_path
    });
    let selected = candidates.next().ok_or_else(|| {
        refuse("Build backing names no public implementation in its exact dependency package")
    })?;
    if candidates.next().is_some() {
        return Err(refuse(
            "Build backing declaration is ambiguous in its dependency package",
        ));
    }
    if !selected.trait_is_boundary
        || selected.has_type_parameters
        || selected.has_lifetime_parameters
    {
        return Err(refuse(
            "Build backing must name a closed implementation of a boundary requirement",
        ));
    }
    Ok(SourceFreeBuildBackingSupply {
        slot: selected.trait_symbol,
        provider: selected.symbol,
    })
}

/// Resolve core unsafe service atoms onto `module`'s published service indices
/// directly from pre-extracted `(identity, atom)` pairs without `FrozenTypedTrees`.
pub fn unsafe_services_from_identities(
    module: &terminal_psi::TerminalModule,
    identities: &[(Arc<str>, language_core::core_vocabulary::UnsafeAtom)],
) -> Result<semantic_vocabulary::dependency_reach::UnsafeServices, Vec<Diagnostic>> {
    if identities.is_empty() {
        return Ok(Default::default());
    }
    let mut canonical = std::borrow::Cow::Borrowed(identities);
    if !identities.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        canonicalize_unsafe_service_identities(canonical.to_mut());
    }
    let Some(max_id) = module
        .interfaces
        .services
        .iter()
        .map(|row| row.id.get())
        .max()
    else {
        return Ok(Default::default());
    };
    // `ServiceId` is 1-based; verify strict ascending order so `slots[raw - 1]`
    // writes each slot at most once and never silently overwrites a duplicate.
    let mut slots = vec![None; max_id as usize];
    let mut previous = 0u64;
    for row in &module.interfaces.services {
        let raw = row.id.get();
        if raw <= previous {
            return Err(vec![
                Diagnostic::error("published service identities are not strictly ordered")
                    .with_refusal_kind(
                        diagnostics::PublicationRefusalKind::AcceptedPublicationFailed,
                    ),
            ]);
        }
        previous = raw;
        slots[(raw - 1) as usize] = module.identities.text(row.identity).and_then(|identity| {
            canonical
                .binary_search_by(|(existing, _)| existing.as_ref().cmp(identity))
                .ok()
                .map(|index| canonical[index].1)
        });
    }
    semantic_vocabulary::dependency_reach::UnsafeServices::from_rows(
        slots.into_iter().enumerate().map(|(index, atom)| {
            (
                semantic_vocabulary::ServiceId::new((index + 1) as u64)
                    .expect("nonzero service id"),
                atom,
            )
        }),
    )
    .map_err(|_| {
        vec![
            Diagnostic::error("published service identities are not dense")
                .with_refusal_kind(diagnostics::PublicationRefusalKind::AcceptedPublicationFailed),
        ]
    })
}

// A side-table producer can discard the source before publication. Authenticate
// installed Core markers in the checked module even when it supplied no mappings.
fn summary_unsafe_services(
    module: &terminal_psi::TerminalModule,
    identities: &[(Arc<str>, language_core::core_vocabulary::UnsafeAtom)],
) -> Result<semantic_vocabulary::dependency_reach::UnsafeServices, Vec<Diagnostic>> {
    use diagnostics::PublicationRefusalKind;
    use language_core::core_vocabulary::UnsafeAtom;

    let refused = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(PublicationRefusalKind::AcceptedPublicationFailed),
        ]
    };
    let mut services = std::borrow::Cow::Borrowed(identities);
    if !module.interfaces.services.is_empty() {
        for atom in UnsafeAtom::ALL {
            let Some(service) = module.retained_core_unsafe_service(atom).map_err(refused)? else {
                continue;
            };
            let identity = module
                .identities
                .text(service.identity)
                .ok_or_else(|| refused("missing retained Core service identity".into()))?;
            if identities
                .iter()
                .any(|(name, mapped)| name.as_ref() == identity && *mapped != atom)
            {
                return Err(refused("conflicting retained Core service identity".into()));
            }
            services.to_mut().push((Arc::from(identity), atom));
        }
    }
    unsafe_services_from_identities(module, &services)
}

#[derive(Debug)]
enum AcceptedSummaryProgram {
    Checked(Arc<CheckedProgram>),
    PreProvedBuild {
        module: Arc<terminal_psi::TerminalModule>,
        build_record_names: Vec<(semantic_vocabulary::StructuralTypeId, Box<str>)>,
        call_site_spans: Vec<(
            semantic_vocabulary::MachineId,
            u8,
            u64,
            source_text::SourceSpan,
        )>,
    },
}

/// Source-free accepted program summary over Stage 06's [`CheckedProgram`] and
/// flat metadata tables, retaining zero `FrozenTypedTrees` or `PreparedTypedTrees`.
#[derive(Debug)]
pub struct AcceptedTerminalSummary {
    program: AcceptedSummaryProgram,
    published_module: Option<Arc<terminal_psi::TerminalModule>>, // Set when publication moved `elaboration.module` out without cloning.
    publication: terminal_codec::TerminalPublication,
    symbol_spans: Vec<(symbols::SymbolHandle, source_text::SourceSpan)>,
    dependency_calls: Vec<lowered_source_publication::SourceDependencyCallSummary>,
    unsafe_service_identities: Vec<(Arc<str>, language_core::core_vocabulary::UnsafeAtom)>,
    build_backings: Vec<BuildBackingSummary>,
    source_selections: Option<crate::TerminalSourceSelections>,
}

impl AcceptedTerminalSummary {
    pub fn from_checked_program(
        closure: Arc<CheckedProgram>,
        publication: terminal_codec::TerminalPublication,
    ) -> Self {
        Self {
            program: AcceptedSummaryProgram::Checked(closure),
            published_module: None,
            publication,
            symbol_spans: Vec::new(),
            dependency_calls: Vec::new(),
            unsafe_service_identities: Vec::new(),
            build_backings: Vec::new(),
            source_selections: None,
        }
    }

    /// Constructs a Build-stage summary from a cryptographically verified
    /// shipped stdlib Format 330 Build artifact without fabricating a
    /// [`CheckedProgram`].
    pub fn from_verified_stdlib_build(
        module: Arc<terminal_psi::TerminalModule>,
        build_record_names: Vec<(semantic_vocabulary::StructuralTypeId, Box<str>)>,
        mut call_site_spans: Vec<(
            semantic_vocabulary::MachineId,
            u8,
            u64,
            source_text::SourceSpan,
        )>,
        dependency_calls: Vec<lowered_source_publication::SourceDependencyCallSummary>,
    ) -> Self {
        call_site_spans.sort_unstable_by_key(|&(machine, kind, site, _)| (machine, kind, site));
        Self {
            program: AcceptedSummaryProgram::PreProvedBuild {
                module,
                build_record_names,
                call_site_spans,
            },
            published_module: None,
            publication: terminal_codec::TerminalPublication::Invocation,
            symbol_spans: Vec::new(),
            dependency_calls,
            unsafe_service_identities: Vec::new(),
            build_backings: Vec::new(),
            source_selections: None,
        }
    }

    pub fn with_published_module(mut self, module: Arc<terminal_psi::TerminalModule>) -> Self {
        self.published_module = Some(module);
        self
    }

    pub fn with_symbol_spans(
        mut self,
        symbol_spans: Vec<(symbols::SymbolHandle, source_text::SourceSpan)>,
    ) -> Self {
        self.symbol_spans = symbol_spans;
        self
    }

    pub fn with_dependency_calls(
        mut self,
        dependency_calls: Vec<lowered_source_publication::SourceDependencyCallSummary>,
    ) -> Self {
        self.dependency_calls = dependency_calls;
        self
    }

    pub fn with_unsafe_service_identities(
        mut self,
        unsafe_service_identities: Vec<(Arc<str>, language_core::core_vocabulary::UnsafeAtom)>,
    ) -> Self {
        self.unsafe_service_identities = unsafe_service_identities;
        self
    }

    pub fn with_build_backings(mut self, build_backings: Vec<BuildBackingSummary>) -> Self {
        self.build_backings = build_backings;
        self
    }

    pub fn with_source_selections(
        mut self,
        source_selections: crate::TerminalSourceSelections,
    ) -> Self {
        self.source_selections = Some(source_selections);
        self
    }

    pub fn closure(&self) -> &CheckedProgram {
        match &self.program {
            AcceptedSummaryProgram::Checked(closure) => closure,
            AcceptedSummaryProgram::PreProvedBuild { .. } => {
                panic!("verified stdlib Build summary does not retain a live CheckedProgram")
            }
        }
    }

    pub fn build_record_names(&self) -> &[(semantic_vocabulary::StructuralTypeId, Box<str>)] {
        match &self.program {
            AcceptedSummaryProgram::Checked(closure) => &closure.elaboration().build_record_names,
            AcceptedSummaryProgram::PreProvedBuild {
                build_record_names, ..
            } => build_record_names,
        }
    }

    pub fn call_site_span(
        &self,
        machine: semantic_vocabulary::MachineId,
        site: terminal_psi::CallSite,
    ) -> Option<source_text::SourceSpan> {
        match &self.program {
            AcceptedSummaryProgram::Checked(closure) => {
                let sources = closure.elaboration().sources.get(machine)?;
                match site {
                    terminal_psi::CallSite::Operation(id) => sources.operations.get(id),
                    terminal_psi::CallSite::Edge(id) => sources.edges.get(id),
                }?
                .span()
            }
            AcceptedSummaryProgram::PreProvedBuild {
                call_site_spans, ..
            } => {
                let (kind, raw_id) = match site {
                    terminal_psi::CallSite::Operation(id) => (0u8, id.get()),
                    terminal_psi::CallSite::Edge(id) => (1u8, id.get()),
                };
                let index = call_site_spans
                    .binary_search_by_key(&(machine, kind, raw_id), |&(m, k, r, _)| (m, k, r))
                    .ok()?;
                Some(call_site_spans[index].3)
            }
        }
    }

    pub fn raw_dependency_calls(
        &self,
    ) -> &[lowered_source_publication::SourceDependencyCallSummary] {
        &self.dependency_calls
    }

    pub fn into_checked_program_and_calls(
        self,
    ) -> Option<(
        Arc<CheckedProgram>,
        Vec<lowered_source_publication::SourceDependencyCallSummary>,
    )> {
        match self.program {
            AcceptedSummaryProgram::Checked(closure) => Some((closure, self.dependency_calls)),
            AcceptedSummaryProgram::PreProvedBuild { .. } => None,
        }
    }

    pub fn module(&self) -> &terminal_psi::TerminalModule {
        if let Some(published) = self.published_module.as_deref() {
            return published;
        }
        match &self.program {
            AcceptedSummaryProgram::Checked(closure) => closure.module(),
            AcceptedSummaryProgram::PreProvedBuild { module, .. } => module,
        }
    }

    pub const fn publication(&self) -> terminal_codec::TerminalPublication {
        self.publication
    }

    pub fn is_invocation(&self) -> bool {
        self.publication != terminal_codec::TerminalPublication::Portable
    }

    pub fn entry(&self) -> Option<semantic_vocabulary::MachineId> {
        match self.module().entry {
            Some(terminal_psi::TargetMachineCallable::Machine(machine)) => Some(machine),
            _ => None,
        }
    }

    pub fn machine_of(
        &self,
        declaration: symbols::SymbolHandle,
    ) -> Option<semantic_vocabulary::MachineId> {
        self.closure()
            .elaboration()
            .machines
            .iter()
            .find_map(|(machine, symbol)| (*symbol == declaration).then_some(machine))
    }

    pub fn symbol_of_machine(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<symbols::SymbolHandle> {
        self.closure().elaboration().machines.get(machine).copied()
    }

    pub fn source_span_of_symbol(
        &self,
        symbol: symbols::SymbolHandle,
    ) -> Option<source_text::SourceSpan> {
        self.symbol_spans
            .iter()
            .find_map(|(candidate, span)| (*candidate == symbol).then_some(*span))
    }

    pub fn machine_sources(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> Option<&terminal_check_tables::program::MachineSources> {
        self.closure().elaboration().sources.get(machine)
    }

    pub fn supplied_requirements(&self) -> &[terminal_check_tables::program::SuppliedRequirement] {
        &self.closure().elaboration().supplied
    }

    pub fn dependency_calls(&self) -> semantic_vocabulary::dependency_reach::DependencyCallOrigins {
        dependency_calls_from_summaries(&self.dependency_calls)
    }

    pub fn source_selections(&self) -> Option<&crate::TerminalSourceSelections> {
        self.source_selections.as_ref()
    }

    pub fn unsafe_services(
        &self,
    ) -> Result<semantic_vocabulary::dependency_reach::UnsafeServices, Vec<Diagnostic>> {
        summary_unsafe_services(self.module(), &self.unsafe_service_identities)
    }

    pub fn boundary_requirements_declared(
        &self,
        context: &(impl BoundaryRequirementSourceContext + ?Sized),
    ) -> Result<Vec<DeclaredBoundaryRequirement>, Diagnostic> {
        boundary_requirements_declared_with_module(
            context,
            self.module(),
            self.closure().elaboration(),
        )
    }

    pub fn boundary_call_reach(
        &self,
        entry: semantic_vocabulary::MachineId,
        implementations: &[terminal_semantics::callable_values::CallableBoundaryImplementation],
        target: Option<&str>,
    ) -> Result<terminal_semantics::callable_values::ReachedBoundaryCalls, Diagnostic> {
        psi_provider_selections::logical_reach::boundary_call_reach(
            self.module(),
            entry,
            implementations,
            target,
        )
    }

    pub fn build_backing_supply(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
        declaration_path: &str,
    ) -> Result<SourceFreeBuildBackingSupply, Vec<Diagnostic>> {
        build_backing_supply_from_summaries(&self.build_backings, package, declaration_path)
    }

    pub fn publish(
        &self,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<crate::ProducedTerminalProgram, Vec<Diagnostic>> {
        publish_checked_program(self.closure(), self.publication, timings)
    }
}
