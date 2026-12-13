//! Publish the source information a Build host needs beside its actual calls.
//!
//! Boundary declarations identify the four compiler-owned protocols. A selection
//! also retains its designated source request and original selecting machine;
//! lowering may place its call in a different machine. Host rows use the emitted
//! machine, operation and boundary together in BuildCallSite, so helpers cannot
//! share a call key.

use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::BuildSelectionRequest;
use crate::declaration_selection::NativeBindingFormation;
use crate::declaration_selection::ProductDeclarationRequest;
use crate::source_state::TypedTrees;
use crate::source_symbols::is_build_protocol;
use crate::{
    AcceptedTerminalSource, BuildCallSite, ProviderSelectionOption, TerminalBuildBindingCall,
    TerminalBuildBindingOperand, TerminalBuildBindingOperation, TerminalBuildFilesystemCall,
    TerminalBuildFilesystemOperation, TerminalBuildNativeLocator, TerminalBuildNativeLocatorKind,
    TerminalBuildQueryCall, TerminalBuildQueryOperation, TerminalBuildRequestCall,
    TerminalBuildRequestOperation, TerminalBuildValueCase, TerminalBuildValueField,
    TerminalBuildValueShape,
};
use diagnostics::Diagnostic;
use language_core::build_protocol::SELECTION_PROTOCOL;
use language_core::build_protocol::SelectionProtocolOperation;
use language_core::bundled_files::BuildCompanionFile;
use semantic_vocabulary::{BoundaryMachineId, InvocationSite, StructuralTypeId};
use std::collections::HashMap;
use std::sync::Arc;
use symbols::SymbolHandle;
use terminal_psi::{StructuralFieldType, StructuralTypeShape, TerminalModule};

#[derive(Default)]
struct CompanionRetentionIndex {
    declarations_by_span: HashMap<source_text::SourceSpan, Vec<usize>>,
    formations_by_span: HashMap<source_text::SourceSpan, Vec<usize>>,
}

impl CompanionRetentionIndex {
    fn retain_unique_declaration(
        &mut self,
        declarations: &mut Vec<Arc<ProductDeclarationRequest>>,
        request: &Arc<ProductDeclarationRequest>,
    ) {
        let bucket = self
            .declarations_by_span
            .entry(request.source_span)
            .or_default();
        if bucket.iter().any(|&existing_index| {
            let existing = &declarations[existing_index];
            Arc::ptr_eq(existing, request) || existing == request
        }) {
            return;
        }
        bucket.push(declarations.len());
        declarations.push(Arc::clone(request));
    }

    fn retain_unique_native_formation(
        &mut self,
        formations: &mut Vec<NativeBindingFormation>,
        formation: NativeBindingFormation,
    ) {
        let bucket = self
            .formations_by_span
            .entry(formation.request.source_span)
            .or_default();
        if bucket
            .iter()
            .any(|&existing_index| formations[existing_index] == formation)
        {
            return;
        }
        bucket.push(formations.len());
        formations.push(formation);
    }

    fn insert_checked_native_formation(
        &mut self,
        formations: &mut Vec<NativeBindingFormation>,
        formation: NativeBindingFormation,
    ) -> Result<(), Diagnostic> {
        let bucket = self
            .formations_by_span
            .entry(formation.request.source_span)
            .or_default();
        for &existing_index in bucket.iter() {
            let prior = &formations[existing_index];
            if prior.request == formation.request {
                if *prior != formation {
                    return Err(refused("native formation has ambiguous source ownership"));
                }
                return Ok(());
            }
        }
        bucket.push(formations.len());
        formations.push(formation);
        Ok(())
    }
}

#[derive(Default)]
pub(crate) struct BuildCompanions {
    pub bindings: Vec<TerminalBuildBindingCall>,
    pub declarations: Vec<Arc<ProductDeclarationRequest>>,
    pub queries: Vec<TerminalBuildQueryCall>,
    pub requests: Vec<TerminalBuildRequestCall>,
    pub filesystem: Vec<TerminalBuildFilesystemCall>,
    pub native_formations: Vec<NativeBindingFormation>,
}

/// Classify the declaration once. Each invocation still supplies its own site and operands.
#[derive(Clone, Copy)]
enum BoundaryOperation<'a> {
    Selection(&'a str),
    Request(Result<TerminalBuildRequestOperation, &'a str>),
    Filesystem(Result<TerminalBuildFilesystemOperation, &'a str>),
    ProductQuery(Result<TerminalBuildQueryOperation, &'a str>),
}

fn classify(source: &TypedTrees, symbol: SymbolHandle) -> Option<BoundaryOperation<'_>> {
    let declaration = source
        .closed_requirement_application(symbol)
        .map_or(symbol, |application| application.template);
    let (owner, requirement) = source.trait_machine_signature(declaration)?;
    let name = requirement.name.as_str();
    if owner.is_boundary {
        if let Some(action) = installed_request_operation(source, owner.symbol, name) {
            return Some(BoundaryOperation::Request(Ok(action)));
        }
        if let Some(action) = installed_filesystem_operation(source, owner.symbol, name) {
            return Some(BoundaryOperation::Filesystem(Ok(action)));
        }
    }
    if is_installed_launcher(source, owner.symbol, name) {
        return Some(BoundaryOperation::Request(Ok(
            TerminalBuildRequestOperation::LaunchProgram,
        )));
    }
    let protocol =
        |name| owner.is_boundary && is_build_protocol(&source.symbols, owner.symbol, name);
    if protocol(SELECTION_PROTOCOL) {
        Some(BoundaryOperation::Selection(name))
    } else if protocol("BuildRequestOperations") {
        Some(BoundaryOperation::Request(request_operation(name)))
    } else if protocol("BuildFilesystemOperations") {
        Some(BoundaryOperation::Filesystem(filesystem_operation(name)))
    } else if protocol("BuildProductOperations") {
        Some(BoundaryOperation::ProductQuery(query_operation(name)))
    } else {
        None
    }
}

fn refused(detail: impl std::fmt::Display) -> Diagnostic {
    Diagnostic::error(format!("no product route yet: {detail}"))
        .with_refusal_kind(diagnostics::PublicationRefusalKind::BuildCompanionRefused)
}

pub(crate) fn produce(
    accepted: &AcceptedTerminalSource,
    module: &TerminalModule,
) -> Result<BuildCompanions, Diagnostic> {
    let source = accepted.source().as_ref();
    let elaboration = &accepted.closure().elaboration();
    let correspondence = accepted.correspondence();
    let mut companions = BuildCompanions::default();
    let mut retention = CompanionRetentionIndex::default();
    let mut formations = crate::source_state::product_operand::NativeBindingFormations::new(source);
    capture_declared_inputs(
        accepted,
        module,
        &mut companions,
        &mut retention,
        &mut formations,
    )?;
    if elaboration.boundaries.is_empty() {
        if correspondence
            .designated
            .iter()
            .any(|(_, rows)| !rows.is_empty())
        {
            return Err(refused(
                "a Build selection's designated operands reached no selection call",
            ));
        }
        return Ok(companions);
    }
    let mut shapes = None;
    let mut native_authors = None;
    let mut protocols = elaboration.boundaries.map(|_, &symbol| (symbol, None));
    let mut operands: Vec<_> = correspondence
        .designated
        .iter()
        .flat_map(|(machine, rows)| {
            rows.iter()
                .map(move |(operation, operands)| ((machine, *operation), Some(operands)))
        })
        .collect();
    if operands.len() > 1 && !operands.is_sorted_by_key(|(site, _)| *site) {
        operands.sort_unstable_by_key(|(site, _)| *site);
    }
    for machine in &module.machines {
        for invocation in machine.boundary_invocations() {
            let boundary = invocation.boundary;
            let Some((symbol, cached)) = protocols.get_mut(boundary) else {
                continue;
            };
            let Some(protocol) = *cached.get_or_insert_with(|| classify(source, *symbol)) else {
                continue;
            };
            let InvocationSite::Operation(operation) = invocation.site else {
                return Err(refused(
                    "a Build host request has no ordinary boundary operation",
                ));
            };
            let site = BuildCallSite {
                machine: machine.id,
                operation,
                boundary,
            };
            match protocol {
                BoundaryOperation::Selection(name) => {
                    let designated = (!operands.is_empty())
                        .then(|| {
                            operands
                                .binary_search_by_key(
                                    &(site.machine, site.operation),
                                    |(site, _)| *site,
                                )
                                .ok()
                                .and_then(|i| operands[i].1.take())
                        })
                        .flatten()
                        .ok_or_else(|| {
                            refused("a Build selection call carries no designated operands")
                        })?;
                    let selection = source
                        .expression_table
                        .build_selection_call(designated.request)
                        .ok_or_else(|| refused("a Build selection lost its designated operands"))?;
                    if name != selection.operation.requirement_name() {
                        return Err(refused(
                            "a Build selection changed its exact protocol requirement",
                        ));
                    }
                    let query = match selection.operation {
                        SelectionProtocolOperation::DescribeParameter => {
                            Some(TerminalBuildQueryOperation::Parameter)
                        }
                        SelectionProtocolOperation::DescribeField => {
                            Some(TerminalBuildQueryOperation::Field)
                        }
                        SelectionProtocolOperation::DescribeCase => {
                            Some(TerminalBuildQueryOperation::Case)
                        }
                        _ => None,
                    };
                    if let Some(action) = query {
                        let BuildSelectionRequest::Declaration(request) = &selection.request else {
                            return Err(refused("a declaration query lost its selected operand"));
                        };
                        request.validate_shape().map_err(refused)?;
                        let (operation, 0) = request
                            .operation
                            .product_recording_operation()
                            .ok_or_else(|| {
                                refused("a declaration query has another request role")
                            })?
                        else {
                            return Err(refused("a declaration query has ordinary operands"));
                        };
                        if operation != selection.operation {
                            return Err(refused(
                                "a declaration query changed its description role",
                            ));
                        }
                        let terminal_psi::BoundaryMachineResult::Structural(result) = &elaboration
                            .module
                            .boundary_machine(boundary)
                            .ok_or_else(|| refused("a declaration query lost its boundary"))?
                            .result
                        else {
                            return Err(refused("a declaration query has no record result"));
                        };
                        let result_shape = collect_shape(
                            module,
                            result.structural_type,
                            ensure_shapes(module, &mut shapes)?,
                        )?;
                        let selecting = *elaboration
                            .machines
                            .get(designated.selecting)
                            .ok_or_else(|| {
                                refused("a declaration query lost its selecting machine")
                            })?;
                        companions.queries.push(TerminalBuildQueryCall {
                            site,
                            action,
                            occurrence: request.source_span,
                            request: Some(Arc::clone(request)),
                            selecting_machine: Some(authored_span(source, selecting)?),
                            static_environment: applied_environment(
                                source,
                                selecting,
                                &request.operands,
                            )?,
                            result_shape: Some(result_shape),
                        });
                        continue;
                    }
                    let row = binding(accepted, module, site, &mut shapes, designated, selection)?;
                    if row.action == TerminalBuildBindingOperation::BindNative {
                        let BuildSelectionRequest::Declaration(request) = &row.request else {
                            return Err(refused(
                                "a native Build binding lost its requirement request",
                            ));
                        };
                        let author = native_authors
                            .get_or_insert_with(|| {
                                crate::source_state::product_operand::ProductRequestAuthors::new(
                                    source,
                                )
                            })
                            .resolve(row.selecting_machine.ok_or_else(|| {
                                refused("a native Build binding lost its selecting machine")
                            })?)
                            .map_err(refused)?;
                        let root = match elaboration.module.entry {
                            Some(terminal_psi::TargetMachineCallable::Machine(root)) => {
                                elaboration.machines.get(root).copied()
                            }
                            _ => None,
                        }
                        .ok_or_else(|| refused("a native Build binding has no exact Build root"))?;
                        let formation = formations
                            .form(author, Some(root), Arc::clone(request))
                            .map_err(refused)?;
                        retention.retain_unique_native_formation(
                            &mut companions.native_formations,
                            formation,
                        );
                    }
                    if let BuildSelectionRequest::Declaration(request) = &row.request {
                        retention.retain_unique_declaration(&mut companions.declarations, request);
                    }
                    companions.bindings.push(row);
                }
                BoundaryOperation::Request(action) => {
                    companions.requests.push(TerminalBuildRequestCall {
                        site,
                        action: action.map_err(|name| unknown("BuildRequestOperations", name))?,
                    });
                }
                BoundaryOperation::Filesystem(action) => {
                    companions.filesystem.push(TerminalBuildFilesystemCall {
                        site,
                        action: action
                            .map_err(|name| unknown("BuildFilesystemOperations", name))?,
                    });
                }
                BoundaryOperation::ProductQuery(action) => {
                    let occurrence = elaboration
                        .sources
                        .get(site.machine)
                        .and_then(|sources| sources.operations.get(site.operation))
                        .copied()
                        .ok_or_else(|| refused("a Build product query lost its source row"))?
                        .span()
                        .ok_or_else(|| {
                            refused("a Build product query has no authored occurrence")
                        })?;
                    let row = TerminalBuildQueryCall {
                        site,
                        action: action.map_err(|name| unknown("BuildProductOperations", name))?,
                        occurrence,
                        request: None,
                        selecting_machine: None,
                        static_environment: None,
                        result_shape: None,
                    };
                    companions.queries.push(row);
                }
            }
        }
    }
    // Every reference the reader carried must have reached a selection call.
    if operands.iter().any(|(_, operand)| operand.is_some()) {
        return Err(refused(
            "a Build selection's designated operands reached no selection call",
        ));
    }
    Ok(companions)
}

/// Whether source admission recognized the file declaring `owner` as the
/// installed Build companion `expected`. Admission checks the supplier, path
/// and complete bytes once per file.
fn declared_in_companion(
    source: &TypedTrees,
    owner: SymbolHandle,
    expected: BuildCompanionFile,
) -> bool {
    source
        .symbols
        .symbol_source_span(owner)
        .and_then(|span| source.symbols.build_companion_file(span))
        == Some(expected)
}

/// A matching declaration in a user package or a modified toolchain file cannot
/// acquire a host service. Call-site and artifact custody are attached above.
fn installed_request_operation(
    source: &TypedTrees,
    owner: SymbolHandle,
    operation: &str,
) -> Option<TerminalBuildRequestOperation> {
    let (file, action) = match (source.symbols.name(owner), operation) {
        ("SandboxOutput", "write") => (
            BuildCompanionFile::SandboxStreams,
            TerminalBuildRequestOperation::SandboxWrite,
        ),
        ("DatagramReplies", "receive") => (
            BuildCompanionFile::SandboxDatagram,
            TerminalBuildRequestOperation::ReceiveDatagram,
        ),
        ("Datagram", "send") => (
            BuildCompanionFile::SandboxDatagram,
            TerminalBuildRequestOperation::SendDatagram,
        ),
        _ => return None,
    };
    declared_in_companion(source, owner, file).then_some(action)
}

/// The invocation may supply the installed system's or `omega::build`'s public
/// filesystem operations.
fn installed_filesystem_operation(
    source: &TypedTrees,
    owner: SymbolHandle,
    operation: &str,
) -> Option<TerminalBuildFilesystemOperation> {
    if source.symbols.name(owner) == "MemoryFilesystemOperations"
        && declared_in_companion(source, owner, BuildCompanionFile::BuildFilesystem)
    {
        return Some(match operation {
            "create" => TerminalBuildFilesystemOperation::MemoryCreate,
            "write" => TerminalBuildFilesystemOperation::MemoryWrite,
            "read" => TerminalBuildFilesystemOperation::MemoryRead,
            "into_view" => TerminalBuildFilesystemOperation::MemoryIntoView,
            "borrow_view" => TerminalBuildFilesystemOperation::MemoryBorrowView,
            "borrow_mutable_view" => TerminalBuildFilesystemOperation::MemoryBorrowMutableView,
            "directory_view" => TerminalBuildFilesystemOperation::DirectoryView,
            _ => return None,
        });
    }
    if source.symbols.name(owner) != "Filesystem" {
        return None;
    }
    let action = match operation {
        "open" => TerminalBuildFilesystemOperation::OpenFile,
        "read" => TerminalBuildFilesystemOperation::ReadFile,
        "close" => TerminalBuildFilesystemOperation::CloseFile,
        "read_all" => TerminalBuildFilesystemOperation::ReadAll,
        "write_all" => TerminalBuildFilesystemOperation::WriteAll,
        "create_dir" => TerminalBuildFilesystemOperation::CreateDirectory,
        _ => return None,
    };
    if declared_in_companion(source, owner, BuildCompanionFile::BuildFilesystem) {
        return Some(action);
    }
    if !declared_in_companion(source, owner, BuildCompanionFile::SystemFilesystem) {
        return None;
    }
    let file = source
        .symbols
        .symbol_source_span(owner)
        .and_then(|span| source.symbols.source_file(span))?;
    source
        .symbols
        .source_files()
        .any(|core| {
            core.origin == source_admission::SourceOrigin::Toolchain
                && core.package_identity.is_none()
                && core
                    .package_root
                    .file_name()
                    .is_some_and(|name| name == "core")
                && core
                    .package_root
                    .parent()
                    .is_some_and(|root| root.join("system") == file.package_root)
        })
        .then_some(action)
}

/// Only the checked machine in the installed Build library may ask the host
/// for this operation. Matching a local trait, method or import alias confers
/// no authority.
fn is_installed_launcher(source: &TypedTrees, owner: SymbolHandle, operation: &str) -> bool {
    source.symbols.name(owner) == "Launcher"
        && operation == "launch_program"
        && declared_in_companion(source, owner, BuildCompanionFile::BuildProgram)
}

fn binding(
    accepted: &AcceptedTerminalSource,
    module: &TerminalModule,
    site: BuildCallSite,
    shapes: &mut Option<NativeLocatorShapes>,
    designated: &lowered_source_publication::DesignatedOperands,
    selection: &crate::source_state::expression::BuildSelectionCall,
) -> Result<TerminalBuildBindingCall, Diagnostic> {
    let source = accepted.source().as_ref();
    let elaboration = &accepted.closure().elaboration();
    let correspondence = accepted.correspondence();
    let request = &selection.request;
    let action = protocol_action(selection.operation)?;
    let native = matches!(request, BuildSelectionRequest::Declaration(declaration)
        if declaration.operation == BuildOperation::NativeBinding);
    let native_export = matches!(request, BuildSelectionRequest::Declaration(declaration)
        if declaration.operation == BuildOperation::NativeExport);
    if (action == TerminalBuildBindingOperation::BindNative && !native)
        || (native
            && !matches!(
                action,
                TerminalBuildBindingOperation::Prepare | TerminalBuildBindingOperation::BindNative
            ))
        || (action == TerminalBuildBindingOperation::ExportNative && !native_export)
        || (native_export
            && !matches!(
                action,
                TerminalBuildBindingOperation::Prepare
                    | TerminalBuildBindingOperation::ExportNative
            ))
    {
        return Err(refused(
            "a native Build binding disagrees with its protocol operation",
        ));
    }
    // The awaited requirement, as the module states it: the trait by its
    // exact owner, its application by the service row, and the receiving
    // slots by the boundaries that service owns. A Build that calls none
    // of the requirements has no slot for a provider to fill.
    let request = request.clone().map_requirement(|_| {
        let service = designated
            .readiness
            .ok_or_else(|| refused("Build provider readiness lost its requirement application"))?;
        let declaration = correspondence
            .readiness
            .iter()
            .find(|(awaited, _)| *awaited == service)
            .map(|(_, declaration)| declaration.clone())
            .ok_or_else(|| refused("Build provider readiness lost its requirement declaration"))?;
        let application = elaboration
            .module
            .interfaces
            .services
            .iter()
            .find(|row| row.id == service)
            .map(|row| row.identity)
            .ok_or_else(|| refused("Build provider readiness names an unpublished service"))?;
        let mut boundaries = elaboration
            .module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| boundary.owning_service == Some(service))
            .map(|boundary| boundary.id)
            .collect::<Vec<_>>();
        if boundaries.len() > 1 && !boundaries.is_sorted() {
            boundaries.sort_unstable();
        }
        Ok(crate::TerminalBuildProviderRequirement {
            declaration,
            application,
            boundaries,
        })
    })?;
    let selecting = elaboration
        .machines
        .get(designated.selecting)
        .copied()
        .ok_or_else(|| refused("a Build selection lost its selecting machine"))?;
    let selecting_machine = if request.requires_lexical_subject() {
        Some(authored_span(source, selecting)?)
    } else {
        None
    };
    let static_environment = applied_environment(source, selecting, request.designated_operands())?;
    let operand = match action {
        TerminalBuildBindingOperation::BindNative => {
            Some(TerminalBuildBindingOperand::NativeLocator(native_locator(
                accepted,
                site.boundary,
                module,
                shapes,
            )?))
        }
        TerminalBuildBindingOperation::ExportNative => {
            Some(TerminalBuildBindingOperand::NativeLocator(
                native_export_locator(accepted, site.boundary, module, shapes)?,
            ))
        }
        TerminalBuildBindingOperation::SelectProviderOption
        | TerminalBuildBindingOperation::SelectProvider => Some(provider_option(
            accepted,
            site.boundary,
            module,
            action == TerminalBuildBindingOperation::SelectProvider,
        )?),
        _ => None,
    };
    Ok(TerminalBuildBindingCall {
        site,
        action,
        request,
        selecting_machine,
        static_environment,
        operand,
    })
}

/// An applied operand in a generic Build helper needs the arguments of the
/// call that executed it. Both a description and a binding use those arguments.
fn applied_environment(
    source: &TypedTrees,
    selecting: SymbolHandle,
    operands: &[crate::declaration_selection::ProductDeclarationOperand],
) -> Result<
    Option<Arc<crate::declaration_selection::product_operands::ProductStaticEnvironment>>,
    Diagnostic,
> {
    if operands.iter().any(|operand| operand.application.is_some()) {
        crate::source_state::product_operand::capture_static_environment(source, selecting)
            .map_err(refused)
    } else {
        Ok(None)
    }
}

fn authored_span(
    source: &TypedTrees,
    machine: SymbolHandle,
) -> Result<source_text::SourceSpan, Diagnostic> {
    source
        .symbols
        .symbol_source_span(source.symbols.authored_origin(machine))
        .ok_or_else(|| refused("a Build selection lost its authored machine coordinate"))
}

/// The host row's action for a selection protocol operation. A description
/// binding and an authored-path binding are the same host action; they
/// differ only in the operands the request carries.
fn protocol_action(
    operation: SelectionProtocolOperation,
) -> Result<TerminalBuildBindingOperation, Diagnostic> {
    use SelectionProtocolOperation as Protocol;
    use TerminalBuildBindingOperation as Action;
    Ok(match operation {
        Protocol::DescribeParameter | Protocol::DescribeField | Protocol::DescribeCase => {
            return Err(refused("a description query cannot mutate Build bindings"));
        }
        Protocol::AwaitProvider => Action::AwaitProvider,
        Protocol::DescribeService => Action::DescribeService,
        Protocol::EnableUnsafe => Action::EnableUnsafe,
        Protocol::Prepare => Action::Prepare,
        Protocol::PrepareTests => Action::PrepareTests,
        Protocol::Bind | Protocol::BindDescription => Action::Bind,
        Protocol::BindNative => Action::BindNative,
        Protocol::ExportNative => Action::ExportNative,
        Protocol::Select => Action::Select,
        Protocol::RegisterTestGroup => Action::RegisterTestGroup,
        Protocol::SelectProvider => Action::SelectProvider,
        Protocol::SelectProviderOption => Action::SelectProviderOption,
        Protocol::Exclude => Action::Exclude,
    })
}

fn unknown(protocol: &str, operation: &str) -> Diagnostic {
    refused(format!(
        "unknown toolchain {protocol} operation `{operation}`"
    ))
}

fn request_operation(name: &str) -> Result<TerminalBuildRequestOperation, &str> {
    use TerminalBuildRequestOperation as Request;
    Ok(match name {
        "extend_workspace" => Request::ExtendWorkspace,
        "copy_bytes" => Request::CopyBytes,
        "artifact_only" => Request::ArtifactOnly,
        "inherit_network" => Request::InheritNetwork,
        "delegate_programs" => Request::DelegateProgram,
        "remap_directory" => Request::RemapDirectory,
        "register_path_dependency" => Request::PathDependency,
        "register_bundled_dependency" => Request::BundledDependency,
        "register_git_dependency" => Request::GitDependency,
        "prepare_dependency" => Request::PrepareDependency,
        "validate_binding" => Request::ValidateBinding,
        "validate_dependency" => Request::ValidateDependency,
        "input_binding" => Request::InputBinding,
        "add_binding" => Request::AddBinding,
        "extend_reach" => Request::ExtendReach,
        "write_log" => Request::LogLine,
        "configure_test_fixture" => Request::ConfigureTestFixture,
        "configure_test_engine" => Request::ConfigureTestEngine,
        "configure_test_tag" => Request::ConfigureTestTag,
        other => return Err(other),
    })
}

fn filesystem_operation(name: &str) -> Result<TerminalBuildFilesystemOperation, &str> {
    use TerminalBuildFilesystemOperation as Operation;
    Ok(match name {
        "forward_directory" => Operation::ForwardDirectory,
        "map_directory" => Operation::MapDirectory,
        "resolve_source" => Operation::ResolveSource,
        "resolve_output" => Operation::ResolveOutput,
        "require" => Operation::Require,
        "can_complete" => Operation::CanComplete,
        "complete" => Operation::Complete,
        "fail" => Operation::Fail,
        "required_path" => Operation::RequiredPath,
        other => return Err(other),
    })
}

fn query_operation(name: &str) -> Result<TerminalBuildQueryOperation, &str> {
    Ok(match name {
        "entry" => TerminalBuildQueryOperation::Entry,
        "schema" => TerminalBuildQueryOperation::Schema,
        "provider" => TerminalBuildQueryOperation::Provider,
        "schema_path" => TerminalBuildQueryOperation::SchemaPath,
        "provider_path" => TerminalBuildQueryOperation::ProviderPath,
        other => return Err(other),
    })
}

fn capture_declared_inputs(
    accepted: &AcceptedTerminalSource,
    module: &TerminalModule,
    companions: &mut BuildCompanions,
    retention: &mut CompanionRetentionIndex,
    formations: &mut crate::source_state::product_operand::NativeBindingFormations<'_>,
) -> Result<(), Diagnostic> {
    let source = accepted.source().as_ref();
    let elaboration = &accepted.closure().elaboration();
    let root = module.entry.and_then(|entry| match entry {
        terminal_psi::TargetMachineCallable::Machine(id) => elaboration.machines.get(id).copied(),
        _ => None,
    });
    let mut selected = arena::HandleSet::new();
    for (_, &symbol) in elaboration.machines.iter() {
        selected.insert(symbol);
    }
    // Formation is checked for source in this compilation even when no branch
    // issues the request. Unselected Product source supplies no Build intent.
    let machines = source
        .machines()
        .iter()
        .filter(|machine| selected.contains(&machine.symbol));
    for occurrence in crate::source_state::product_operand::selections_in_machines(source, machines)
    {
        let declaration = occurrence.request;
        retention.retain_unique_declaration(&mut companions.declarations, &declaration);
        if declaration.operation != BuildOperation::NativeBinding {
            continue;
        }
        let formation = formations
            .form(occurrence.machine, root, declaration)
            .map_err(refused)?;
        retention.insert_checked_native_formation(&mut companions.native_formations, formation)?;
    }
    Ok(())
}

/// Resolve the evaluated option from its concrete prelude declaration. A named
/// target may be followed by a composition mode or an issued group loan.
fn provider_option(
    accepted: &AcceptedTerminalSource,
    boundary: BoundaryMachineId,
    module: &TerminalModule,
    targeted: bool,
) -> Result<TerminalBuildBindingOperand, Diagnostic> {
    use semantic_vocabulary::source_selections::{CompositionMode, ProductTarget};

    let expected = if targeted {
        "a targeted provider selection requires CompositionMode or an issued TestGroup"
    } else {
        "a provider selection option must be the toolchain BuildTarget or CompositionMode"
    };
    if targeted {
        let signature = module
            .boundary_machine(boundary)
            .ok_or_else(|| refused("targeted provider selection lost its checked signature"))?;
        if let [parameter] = signature.structural_parameters.as_slice()
            && parameter.access != terminal_psi::StructuralAccess::Owned
        {
            let referent = parameter.structural_type;
            let mut owners = accepted
                .correspondence()
                .records
                .iter()
                .filter(|row| row.record == referent);
            let symbols = &accepted.source().symbols;
            if owners.next().is_some_and(|owner| {
                symbols.is_build_prelude_symbol(owner.declaration)
                    && symbols.name(owner.declaration) == "TestGroupSettings"
            }) && owners.next().is_none()
            {
                return Ok(TerminalBuildBindingOperand::TestGroup { referent });
            }
            return Err(refused(expected));
        }
    }
    let record = owned_binding_operand(accepted, boundary, module, expected)?;
    let structural_type = record.record;
    let symbols = &accepted.source().symbols;
    let name = symbols.name(record.declaration);
    if !symbols.is_build_prelude_symbol(record.declaration)
        || !(name == "CompositionMode" || (!targeted && name == "BuildTarget"))
    {
        return Err(Diagnostic::error(expected)
            .with_refusal_kind(diagnostics::PublicationRefusalKind::BuildCompanionRefused));
    }
    let Some(StructuralTypeShape::Sum { cases }) = module
        .structural_type(structural_type)
        .map(|row| &row.shape)
    else {
        return Err(refused(
            "a provider selection option must be a BuildTarget or CompositionMode",
        ));
    };
    let cases = cases
        .iter()
        .map(|case| {
            let case_name = label(module, case.identity)?;
            let choice = match (name, case_name) {
                ("CompositionMode", "Fused") => {
                    Some(ProviderSelectionOption::Mode(CompositionMode::Fused))
                }
                ("CompositionMode", "Independent") => {
                    Some(ProviderSelectionOption::Mode(CompositionMode::Independent))
                }
                ("BuildTarget", target) => ProductTarget::ALL
                    .into_iter()
                    .find(|profile| profile.source_case() == target)
                    .map(ProviderSelectionOption::Target),
                _ => None,
            };
            let choice = choice.filter(|_| case.fields.is_empty()).ok_or_else(|| {
                refused("a provider selection option must be a BuildTarget or CompositionMode case")
            })?;
            Ok((case.id, choice))
        })
        .collect::<Result<Vec<_>, Diagnostic>>()?;
    Ok(TerminalBuildBindingOperand::ProviderOption {
        structural_type,
        cases,
    })
}

/// A Build protocol consumes one owned value under the declaration of its
/// specialized boundary parameter. Read that declaration from the producing IR.
fn owned_binding_operand<'a>(
    accepted: &'a AcceptedTerminalSource,
    boundary: BoundaryMachineId,
    module: &TerminalModule,
    expected: &'static str,
) -> Result<&'a crate::source_state::SourceRecordCorrespondence, Diagnostic> {
    let signature = module
        .boundary_machine(boundary)
        .ok_or_else(|| refused("Build selection lost its checked boundary signature"))?;
    let [parameter] = signature.structural_parameters.as_slice() else {
        return Err(Diagnostic::error(expected)
            .with_refusal_kind(diagnostics::PublicationRefusalKind::BuildCompanionRefused));
    };
    if parameter.access != terminal_psi::StructuralAccess::Owned {
        return Err(Diagnostic::error(expected)
            .with_refusal_kind(diagnostics::PublicationRefusalKind::BuildCompanionRefused));
    }
    let mut sources = accepted
        .correspondence()
        .records
        .iter()
        .filter(|row| row.record == parameter.structural_type);
    match (sources.next(), sources.next()) {
        (Some(record), None) => Ok(record),
        (None, _) => Err(Diagnostic::error(expected)
            .with_refusal_kind(diagnostics::PublicationRefusalKind::BuildCompanionRefused)),
        _ => Err(refused(
            "Build structural operand has no unique source declaration",
        )),
    }
}

fn native_locator(
    source: &AcceptedTerminalSource,
    boundary: BoundaryMachineId,
    module: &TerminalModule,
    shapes: &mut Option<NativeLocatorShapes>,
) -> Result<TerminalBuildNativeLocator, Diagnostic> {
    let record = owned_binding_operand(
        source,
        boundary,
        module,
        "native binding requires one owned structural locator",
    )?;
    let typed = source.source().as_ref();
    let kind = if crate::source_state::native_locators::is_function_field_binding(
        typed,
        record.declaration,
    )
    .map_err(|diagnostics| refused(diagnostics::join_messages(&diagnostics)))?
    {
        TerminalBuildNativeLocatorKind::FunctionFieldBinding
    } else {
        let application = record.application.as_ref().ok_or_else(|| {
            refused("native locator needs its concrete source type application to establish byte widths")
        })?;
        let widths =
            crate::source_state::native_locators::application_widths(typed, application.reference)
                .map_err(|diagnostics| refused(diagnostics::join_messages(&diagnostics)))?;
        TerminalBuildNativeLocatorKind::ForeignBinding { widths }
    };
    let shape = collect_shape(module, record.record, ensure_shapes(module, shapes)?)?;
    Ok(TerminalBuildNativeLocator {
        structural_type: record.record,
        kind,
        shape,
    })
}

fn native_export_locator(
    source: &AcceptedTerminalSource,
    boundary: BoundaryMachineId,
    module: &TerminalModule,
    shapes: &mut Option<NativeLocatorShapes>,
) -> Result<TerminalBuildNativeLocator, Diagnostic> {
    let record = owned_binding_operand(
        source,
        boundary,
        module,
        "native export requires one owned structural ForeignExport locator",
    )?;
    let typed = source.source().as_ref();
    let application = record.application.as_ref().ok_or_else(|| {
        refused(
            "foreign export locator needs its concrete source type application to establish byte widths",
        )
    })?;
    let widths = crate::source_state::native_locators::export_application_widths(
        typed,
        application.reference,
    )
    .map_err(|diagnostics| refused(diagnostics::join_messages(&diagnostics)))?;
    let shape = collect_shape(module, record.record, ensure_shapes(module, shapes)?)?;
    Ok(TerminalBuildNativeLocator {
        structural_type: record.record,
        kind: TerminalBuildNativeLocatorKind::ForeignExport { widths },
        shape,
    })
}

enum LocatorShapeState {
    Unread,
    Active,
    Ready(Arc<TerminalBuildValueShape>),
}

struct NativeLocatorShapes {
    rows: Vec<(StructuralTypeId, LocatorShapeState)>,
}

fn ensure_shapes<'a>(
    module: &TerminalModule,
    shapes: &'a mut Option<NativeLocatorShapes>,
) -> Result<&'a mut NativeLocatorShapes, Diagnostic> {
    if shapes.is_none() {
        *shapes = Some(NativeLocatorShapes::new(module)?);
    }
    Ok(shapes.as_mut().expect("initialized above"))
}

impl NativeLocatorShapes {
    fn new(module: &TerminalModule) -> Result<Self, Diagnostic> {
        let mut rows = module
            .types
            .structural_types
            .iter()
            .map(|row| (row.id, LocatorShapeState::Unread))
            .collect::<Vec<_>>();
        if rows.len() > 1 {
            if !rows.is_sorted_by_key(|(id, _)| *id) {
                rows.sort_unstable_by_key(|(id, _)| *id);
            }
            if rows.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(refused("native locator type rows repeat an identity"));
            }
        }
        Ok(Self { rows })
    }

    fn position_of(&self, id: StructuralTypeId) -> Option<usize> {
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && self.rows.get(slot).is_some_and(|(row_id, _)| *row_id == id)
        {
            return Some(slot);
        }
        self.rows
            .binary_search_by_key(&id, |(row_id, _)| *row_id)
            .ok()
    }
}

fn collect_shape(
    module: &TerminalModule,
    id: StructuralTypeId,
    shapes: &mut NativeLocatorShapes,
) -> Result<Arc<TerminalBuildValueShape>, Diagnostic> {
    let position = shapes
        .position_of(id)
        .ok_or_else(|| refused("native locator child has no declaration"))?;
    match &shapes.rows[position].1 {
        LocatorShapeState::Ready(shape) => return Ok(Arc::clone(shape)),
        LocatorShapeState::Active => {
            return Err(refused("native locator has a recursive owned shape"));
        }
        LocatorShapeState::Unread => {}
    }
    shapes.rows[position].1 = LocatorShapeState::Active;
    let invalid_locator = |detail: &'static str| {
        Diagnostic::error(detail)
            .with_refusal_kind(diagnostics::PublicationRefusalKind::InvalidNativeLocator)
    };
    let row = module
        .structural_type(id)
        .ok_or_else(|| invalid_locator("native locator child has no declaration"))?;
    if row.owns_linear_claim || row.quotient_carrier.is_some() {
        return Err(invalid_locator(
            "native locator cannot retain linear claims or quotient storage",
        ));
    }
    let shape = match &row.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => TerminalBuildValueShape::Scalar(*scalar),
        StructuralTypeShape::ByteSequence(carrier) if carrier.is_shared_readable_view() => {
            TerminalBuildValueShape::Bytes
        }
        StructuralTypeShape::Record { fields, .. } => {
            let mut retained = Vec::with_capacity(fields.len());
            for field in fields {
                if field.relevance.is_erased() {
                    return Err(refused("a Build record contains an erased field"));
                }
                let shape = match field.field_type {
                    StructuralFieldType::Scalar(scalar) => {
                        Arc::new(TerminalBuildValueShape::Scalar(scalar))
                    }
                    StructuralFieldType::Structural(child) => collect_shape(module, child, shapes)?,
                    StructuralFieldType::ByteSequence(carrier)
                        if carrier.is_shared_readable_view() =>
                    {
                        Arc::new(TerminalBuildValueShape::Bytes)
                    }
                    _ => return Err(refused("a Build record has unsupported field storage")),
                };
                retained.push(TerminalBuildValueField {
                    id: field.id,
                    name: label(module, field.identity)?.to_owned(),
                    shape,
                });
            }
            TerminalBuildValueShape::Record { fields: retained }
        }
        StructuralTypeShape::FixedArray { element, length } => TerminalBuildValueShape::Array {
            length: length.literal().ok_or_else(|| {
                invalid_locator("native locator requires a closed array extent")
            })?,
            element: collect_shape(module, *element, shapes)?,
        },
        StructuralTypeShape::Sum { cases } => TerminalBuildValueShape::Sum {
            cases: cases
                .iter()
                .map(|case| {
                    Ok(TerminalBuildValueCase {
                        id: case.id,
                        name: label(module, case.identity)?.to_owned(),
                        fields: case
                            .fields
                            .iter()
                            .map(|field| {
                                if field.relevance.is_erased() {
                                    return Err(invalid_locator(
                                        "native locator cannot consume erased fields",
                                    ));
                                }
                                let shape = match field.field_type {
                                    StructuralFieldType::Scalar(scalar) => {
                                        Arc::new(TerminalBuildValueShape::Scalar(scalar))
                                    }
                                    StructuralFieldType::Structural(child) => {
                                        collect_shape(module, child, shapes)?
                                    }
                                    _ => {
                                        return Err(invalid_locator(
                                            "native locator field is not an owned scalar or structural value",
                                        ));
                                    }
                                };
                                Ok(TerminalBuildValueField {
                                    id: field.id,
                                    name: label(module, field.identity)?.to_owned(),
                                    shape,
                                })
                            })
                            .collect::<Result<_, Diagnostic>>()?,
                    })
                })
                .collect::<Result<_, Diagnostic>>()?,
        },
        _ => {
            return Err(invalid_locator(
                "native locator cannot retain references, views or opaque storage",
            ));
        }
    };
    let shape = Arc::new(shape);
    shapes.rows[position].1 = LocatorShapeState::Ready(Arc::clone(&shape));
    Ok(shape)
}
fn label(
    module: &TerminalModule,
    identity: terminal_psi::TerminalIdentityIndex,
) -> Result<&str, Diagnostic> {
    module.identities.text(identity).ok_or_else(|| {
        Diagnostic::error("native locator descriptor label is absent")
            .with_refusal_kind(diagnostics::PublicationRefusalKind::InvalidNativeLocator)
    })
}

#[cfg(test)]
mod tests {
    use super::{
        LocatorShapeState, NativeLocatorShapes, SelectionProtocolOperation,
        TerminalBuildBindingOperation, TerminalBuildFilesystemOperation,
        TerminalBuildQueryOperation, TerminalBuildRequestOperation, filesystem_operation,
        protocol_action, query_operation, request_operation,
    };
    use semantic_vocabulary::StructuralTypeId;

    #[test]
    fn locator_shape_position_of_supports_direct_probe_and_sparse_fallback() {
        let dense = NativeLocatorShapes {
            rows: vec![
                (StructuralTypeId::new(1).unwrap(), LocatorShapeState::Unread),
                (StructuralTypeId::new(2).unwrap(), LocatorShapeState::Unread),
                (StructuralTypeId::new(5).unwrap(), LocatorShapeState::Unread),
                (StructuralTypeId::new(9).unwrap(), LocatorShapeState::Unread),
            ],
        };
        assert_eq!(
            dense.position_of(StructuralTypeId::new(1).unwrap()),
            Some(0)
        );
        assert_eq!(
            dense.position_of(StructuralTypeId::new(2).unwrap()),
            Some(1)
        );
        assert_eq!(
            dense.position_of(StructuralTypeId::new(5).unwrap()),
            Some(2)
        );
        assert_eq!(
            dense.position_of(StructuralTypeId::new(9).unwrap()),
            Some(3)
        );
        assert_eq!(dense.position_of(StructuralTypeId::new(3).unwrap()), None);
    }

    #[test]
    fn protocol_and_operation_classifiers_match_declared_actions() {
        assert!(protocol_action(SelectionProtocolOperation::DescribeParameter).is_err());
        assert!(protocol_action(SelectionProtocolOperation::DescribeField).is_err());
        assert!(protocol_action(SelectionProtocolOperation::DescribeCase).is_err());
        assert_eq!(
            protocol_action(SelectionProtocolOperation::BindNative).unwrap(),
            TerminalBuildBindingOperation::BindNative
        );
        assert_eq!(
            protocol_action(SelectionProtocolOperation::BindDescription).unwrap(),
            TerminalBuildBindingOperation::Bind
        );
        assert_eq!(
            request_operation("extend_workspace"),
            Ok(TerminalBuildRequestOperation::ExtendWorkspace)
        );
        assert_eq!(request_operation("unknown_op"), Err("unknown_op"));
        assert_eq!(
            filesystem_operation("resolve_output"),
            Ok(TerminalBuildFilesystemOperation::ResolveOutput)
        );
        assert_eq!(
            query_operation("provider_path"),
            Ok(TerminalBuildQueryOperation::ProviderPath)
        );
    }
}
