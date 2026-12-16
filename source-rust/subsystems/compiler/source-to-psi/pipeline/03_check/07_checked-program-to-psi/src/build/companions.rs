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

/// Source-free classification of a boundary declaration for Build companion
/// production. Each invocation still supplies its own site and operands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BuildBoundaryClassification {
    Selection(String),
    Request(Result<TerminalBuildRequestOperation, String>),
    Filesystem(Result<TerminalBuildFilesystemOperation, String>),
    ProductQuery(Result<TerminalBuildQueryOperation, String>),
}

/// Source-free summary of a `build_selection_call` expression node.
#[derive(Clone, Debug)]
pub struct BuildSelectionCallSummary {
    pub operation: SelectionProtocolOperation,
    pub request: BuildSelectionRequest<crate::source_state::types::TypeReferenceHandle>,
}

/// Source-free summary of a declared product selection occurrence inside a
/// machine.
#[derive(Clone, Debug)]
pub struct DeclaredBuildSelectionOccurrence {
    pub machine: SymbolHandle,
    pub request: Arc<ProductDeclarationRequest>,
}

/// Source-free classification of a Build prelude operand type declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildPreludeOperandKind {
    TestGroupSettings,
    CompositionMode,
    BuildTarget,
}

/// Source context for producing Build companions without reading
/// `FrozenTypedTrees` expression, product-operand, or native-locator tables
/// directly.
pub trait BuildCompanionsSourceContext {
    fn classify_boundary(&self, symbol: SymbolHandle) -> Option<BuildBoundaryClassification>;

    fn build_selection_call(
        &self,
        request: arena::Handle<crate::source_state::expression::BuildSelectionCall>,
    ) -> Option<BuildSelectionCallSummary>;

    fn authored_machine_span(
        &self,
        machine: SymbolHandle,
    ) -> Result<source_text::SourceSpan, Diagnostic>;

    fn capture_static_environment(
        &self,
        selecting: SymbolHandle,
    ) -> Result<
        Option<Arc<crate::declaration_selection::product_operands::ProductStaticEnvironment>>,
        Diagnostic,
    >;

    fn resolve_native_request_author(
        &mut self,
        selecting_span: source_text::SourceSpan,
    ) -> Result<SymbolHandle, Diagnostic>;

    fn form_native_binding(
        &mut self,
        author: SymbolHandle,
        root: Option<SymbolHandle>,
        request: Arc<ProductDeclarationRequest>,
    ) -> Result<NativeBindingFormation, Diagnostic>;

    fn declared_selections_in_machines(
        &self,
        selected_machines: &arena::HandleSet<symbols::Symbol>,
    ) -> Vec<DeclaredBuildSelectionOccurrence>;

    fn build_prelude_operand_kind(
        &self,
        declaration: SymbolHandle,
    ) -> Option<BuildPreludeOperandKind>;

    fn classify_native_locator(
        &self,
        record: StructuralTypeId,
        declaration: SymbolHandle,
    ) -> Result<TerminalBuildNativeLocatorKind, Diagnostic>;

    fn classify_native_export_locator(
        &self,
        record: StructuralTypeId,
        declaration: SymbolHandle,
    ) -> Result<TerminalBuildNativeLocatorKind, Diagnostic>;
}

/// Fail-closed [`BuildCompanionsSourceContext`] for source-free publications
/// that carry no `FrozenTypedTrees` AST tables.
#[derive(Debug, Default, Clone, Copy)]
pub struct SourceFreeBuildCompanionsContext;

impl BuildCompanionsSourceContext for SourceFreeBuildCompanionsContext {
    fn classify_boundary(&self, _symbol: SymbolHandle) -> Option<BuildBoundaryClassification> {
        None
    }

    fn build_selection_call(
        &self,
        _request: arena::Handle<crate::source_state::expression::BuildSelectionCall>,
    ) -> Option<BuildSelectionCallSummary> {
        None
    }

    fn authored_machine_span(
        &self,
        _machine: SymbolHandle,
    ) -> Result<source_text::SourceSpan, Diagnostic> {
        Err(refused(
            "a Build selection lost its authored machine coordinate",
        ))
    }

    fn capture_static_environment(
        &self,
        _selecting: SymbolHandle,
    ) -> Result<
        Option<Arc<crate::declaration_selection::product_operands::ProductStaticEnvironment>>,
        Diagnostic,
    > {
        Err(refused(
            "Build static environment metadata is unavailable in source-free context",
        ))
    }

    fn resolve_native_request_author(
        &mut self,
        _selecting_span: source_text::SourceSpan,
    ) -> Result<SymbolHandle, Diagnostic> {
        Err(refused(
            "native Build request author metadata is unavailable in source-free context",
        ))
    }

    fn form_native_binding(
        &mut self,
        _author: SymbolHandle,
        _root: Option<SymbolHandle>,
        _request: Arc<ProductDeclarationRequest>,
    ) -> Result<NativeBindingFormation, Diagnostic> {
        Err(refused(
            "native Build binding formation metadata is unavailable in source-free context",
        ))
    }

    fn declared_selections_in_machines(
        &self,
        _selected_machines: &arena::HandleSet<symbols::Symbol>,
    ) -> Vec<DeclaredBuildSelectionOccurrence> {
        Vec::new()
    }

    fn build_prelude_operand_kind(
        &self,
        _declaration: SymbolHandle,
    ) -> Option<BuildPreludeOperandKind> {
        None
    }

    fn classify_native_locator(
        &self,
        _record: StructuralTypeId,
        _declaration: SymbolHandle,
    ) -> Result<TerminalBuildNativeLocatorKind, Diagnostic> {
        Err(refused(
            "native locator metadata is unavailable in source-free context",
        ))
    }

    fn classify_native_export_locator(
        &self,
        _record: StructuralTypeId,
        _declaration: SymbolHandle,
    ) -> Result<TerminalBuildNativeLocatorKind, Diagnostic> {
        Err(refused(
            "native export locator metadata is unavailable in source-free context",
        ))
    }
}

/// Side-table [`BuildCompanionsSourceContext`] backed by flat, AST-free lookup
/// tables (zero `FrozenTypedTrees` or `SyntaxTrees`). Missing entries fail closed.
#[derive(Default)]
pub struct SideTableBuildCompanionsContext {
    pub boundaries: Vec<(SymbolHandle, BuildBoundaryClassification)>,
    pub selection_calls: Vec<(
        arena::Handle<crate::source_state::expression::BuildSelectionCall>,
        BuildSelectionCallSummary,
    )>,
    pub machine_spans: Vec<(SymbolHandle, source_text::SourceSpan)>,
    pub static_environments: Vec<(
        SymbolHandle,
        Option<Arc<crate::declaration_selection::product_operands::ProductStaticEnvironment>>,
    )>,
    pub native_request_authors: Vec<(source_text::SourceSpan, SymbolHandle)>,
    pub native_formations: Vec<(
        (SymbolHandle, Option<SymbolHandle>, source_text::SourceSpan),
        NativeBindingFormation,
    )>,
    pub declared_selections: Vec<DeclaredBuildSelectionOccurrence>,
    pub prelude_operands: Vec<(SymbolHandle, BuildPreludeOperandKind)>,
    pub native_locators: Vec<(
        (StructuralTypeId, SymbolHandle),
        TerminalBuildNativeLocatorKind,
    )>,
    pub native_export_locators: Vec<(
        (StructuralTypeId, SymbolHandle),
        TerminalBuildNativeLocatorKind,
    )>,
}

impl BuildCompanionsSourceContext for SideTableBuildCompanionsContext {
    fn classify_boundary(&self, symbol: SymbolHandle) -> Option<BuildBoundaryClassification> {
        self.boundaries
            .iter()
            .find_map(|(candidate, classification)| {
                (*candidate == symbol).then(|| classification.clone())
            })
    }

    fn build_selection_call(
        &self,
        request: arena::Handle<crate::source_state::expression::BuildSelectionCall>,
    ) -> Option<BuildSelectionCallSummary> {
        self.selection_calls
            .iter()
            .find_map(|(candidate, summary)| (*candidate == request).then(|| summary.clone()))
    }

    fn authored_machine_span(
        &self,
        machine: SymbolHandle,
    ) -> Result<source_text::SourceSpan, Diagnostic> {
        self.machine_spans
            .iter()
            .find_map(|(candidate, span)| (*candidate == machine).then_some(*span))
            .ok_or_else(|| refused("a Build selection lost its authored machine coordinate"))
    }

    fn capture_static_environment(
        &self,
        selecting: SymbolHandle,
    ) -> Result<
        Option<Arc<crate::declaration_selection::product_operands::ProductStaticEnvironment>>,
        Diagnostic,
    > {
        self.static_environments
            .iter()
            .find_map(|(candidate, env)| (*candidate == selecting).then(|| env.clone()))
            .ok_or_else(|| {
                refused("Build static environment metadata is unavailable in side-table context")
            })
    }

    fn resolve_native_request_author(
        &mut self,
        selecting_span: source_text::SourceSpan,
    ) -> Result<SymbolHandle, Diagnostic> {
        self.native_request_authors
            .iter()
            .find_map(|(span, author)| (*span == selecting_span).then_some(*author))
            .ok_or_else(|| {
                refused("native Build request author metadata is unavailable in side-table context")
            })
    }

    fn form_native_binding(
        &mut self,
        author: SymbolHandle,
        root: Option<SymbolHandle>,
        request: Arc<ProductDeclarationRequest>,
    ) -> Result<NativeBindingFormation, Diagnostic> {
        self.native_formations
            .iter()
            .find_map(|((entry_author, entry_root, entry_span), formation)| {
                (*entry_author == author
                    && *entry_root == root
                    && *entry_span == request.source_span)
                    .then(|| formation.clone())
            })
            .ok_or_else(|| {
                refused(
                    "native Build binding formation metadata is unavailable in side-table context",
                )
            })
    }

    fn declared_selections_in_machines(
        &self,
        selected_machines: &arena::HandleSet<symbols::Symbol>,
    ) -> Vec<DeclaredBuildSelectionOccurrence> {
        self.declared_selections
            .iter()
            .filter(|occurrence| selected_machines.contains(&occurrence.machine))
            .cloned()
            .collect()
    }

    fn build_prelude_operand_kind(
        &self,
        declaration: SymbolHandle,
    ) -> Option<BuildPreludeOperandKind> {
        self.prelude_operands
            .iter()
            .find_map(|(candidate, kind)| (*candidate == declaration).then_some(*kind))
    }

    fn classify_native_locator(
        &self,
        record: StructuralTypeId,
        declaration: SymbolHandle,
    ) -> Result<TerminalBuildNativeLocatorKind, Diagnostic> {
        self.native_locators
            .iter()
            .find_map(|((entry_record, entry_decl), kind)| {
                (*entry_record == record && *entry_decl == declaration).then(|| kind.clone())
            })
            .ok_or_else(|| refused("native locator metadata is unavailable in side-table context"))
    }

    fn classify_native_export_locator(
        &self,
        record: StructuralTypeId,
        declaration: SymbolHandle,
    ) -> Result<TerminalBuildNativeLocatorKind, Diagnostic> {
        self.native_export_locators
            .iter()
            .find_map(|((entry_record, entry_decl), kind)| {
                (*entry_record == record && *entry_decl == declaration).then(|| kind.clone())
            })
            .ok_or_else(|| {
                refused("native export locator metadata is unavailable in side-table context")
            })
    }
}

struct TypedTreesCompanionsContext<'a> {
    source: &'a TypedTrees,
    records: &'a [crate::source_state::SourceRecordCorrespondence],
    formations: crate::source_state::product_operand::NativeBindingFormations<'a>,
    native_authors: Option<crate::source_state::product_operand::ProductRequestAuthors<'a>>,
}

impl<'a> TypedTreesCompanionsContext<'a> {
    fn new(
        source: &'a TypedTrees,
        records: &'a [crate::source_state::SourceRecordCorrespondence],
    ) -> Self {
        Self {
            source,
            records,
            formations: crate::source_state::product_operand::NativeBindingFormations::new(source),
            native_authors: None,
        }
    }

    fn unique_record(
        &self,
        record: StructuralTypeId,
    ) -> Option<&'a crate::source_state::SourceRecordCorrespondence> {
        let mut matches = self.records.iter().filter(|row| row.record == record);
        match (matches.next(), matches.next()) {
            (Some(found), None) => Some(found),
            _ => None,
        }
    }
}

impl BuildCompanionsSourceContext for TypedTreesCompanionsContext<'_> {
    fn classify_boundary(&self, symbol: SymbolHandle) -> Option<BuildBoundaryClassification> {
        classify(self.source, symbol)
    }

    fn build_selection_call(
        &self,
        request: arena::Handle<crate::source_state::expression::BuildSelectionCall>,
    ) -> Option<BuildSelectionCallSummary> {
        let selection = self.source.expression_table.build_selection_call(request)?;
        Some(BuildSelectionCallSummary {
            operation: selection.operation,
            request: selection.request.clone(),
        })
    }

    fn authored_machine_span(
        &self,
        machine: SymbolHandle,
    ) -> Result<source_text::SourceSpan, Diagnostic> {
        authored_span(self.source, machine)
    }

    fn capture_static_environment(
        &self,
        selecting: SymbolHandle,
    ) -> Result<
        Option<Arc<crate::declaration_selection::product_operands::ProductStaticEnvironment>>,
        Diagnostic,
    > {
        crate::source_state::product_operand::capture_static_environment(self.source, selecting)
            .map_err(refused)
    }

    fn resolve_native_request_author(
        &mut self,
        selecting_span: source_text::SourceSpan,
    ) -> Result<SymbolHandle, Diagnostic> {
        let source = self.source;
        self.native_authors
            .get_or_insert_with(|| {
                crate::source_state::product_operand::ProductRequestAuthors::new(source)
            })
            .resolve(selecting_span)
            .map_err(refused)
    }

    fn form_native_binding(
        &mut self,
        author: SymbolHandle,
        root: Option<SymbolHandle>,
        request: Arc<ProductDeclarationRequest>,
    ) -> Result<NativeBindingFormation, Diagnostic> {
        self.formations.form(author, root, request).map_err(refused)
    }

    fn declared_selections_in_machines(
        &self,
        selected_machines: &arena::HandleSet<symbols::Symbol>,
    ) -> Vec<DeclaredBuildSelectionOccurrence> {
        let machines = self
            .source
            .machines()
            .iter()
            .filter(|machine| selected_machines.contains(&machine.symbol));
        crate::source_state::product_operand::selections_in_machines(self.source, machines)
            .into_iter()
            .map(|occurrence| DeclaredBuildSelectionOccurrence {
                machine: occurrence.machine,
                request: occurrence.request,
            })
            .collect()
    }

    fn build_prelude_operand_kind(
        &self,
        declaration: SymbolHandle,
    ) -> Option<BuildPreludeOperandKind> {
        if !self.source.symbols.is_build_prelude_symbol(declaration) {
            return None;
        }
        match self.source.symbols.name(declaration) {
            "TestGroupSettings" => Some(BuildPreludeOperandKind::TestGroupSettings),
            "CompositionMode" => Some(BuildPreludeOperandKind::CompositionMode),
            "BuildTarget" => Some(BuildPreludeOperandKind::BuildTarget),
            _ => None,
        }
    }

    fn classify_native_locator(
        &self,
        record: StructuralTypeId,
        declaration: SymbolHandle,
    ) -> Result<TerminalBuildNativeLocatorKind, Diagnostic> {
        if crate::source_state::native_locators::is_function_field_binding(self.source, declaration)
            .map_err(|diagnostics| refused(diagnostics::join_messages(&diagnostics)))?
        {
            return Ok(TerminalBuildNativeLocatorKind::FunctionFieldBinding);
        }
        let record = self
            .unique_record(record)
            .ok_or_else(|| refused("Build structural operand has no unique source declaration"))?;
        let application = record.application.as_ref().ok_or_else(|| {
            refused(
                "native locator needs its concrete source type application to establish byte widths",
            )
        })?;
        let widths = crate::source_state::native_locators::application_widths(
            self.source,
            application.reference,
        )
        .map_err(|diagnostics| refused(diagnostics::join_messages(&diagnostics)))?;
        Ok(TerminalBuildNativeLocatorKind::ForeignBinding { widths })
    }

    fn classify_native_export_locator(
        &self,
        record: StructuralTypeId,
        _declaration: SymbolHandle,
    ) -> Result<TerminalBuildNativeLocatorKind, Diagnostic> {
        let record = self
            .unique_record(record)
            .ok_or_else(|| refused("Build structural operand has no unique source declaration"))?;
        let application = record.application.as_ref().ok_or_else(|| {
            refused(
                "foreign export locator needs its concrete source type application to establish byte widths",
            )
        })?;
        let widths = crate::source_state::native_locators::export_application_widths(
            self.source,
            application.reference,
        )
        .map_err(|diagnostics| refused(diagnostics::join_messages(&diagnostics)))?;
        Ok(TerminalBuildNativeLocatorKind::ForeignExport { widths })
    }
}

fn classify(source: &TypedTrees, symbol: SymbolHandle) -> Option<BuildBoundaryClassification> {
    let declaration = source
        .closed_requirement_application(symbol)
        .map_or(symbol, |application| application.template);
    let (owner, requirement) = source.trait_machine_signature(declaration)?;
    let name = requirement.name.as_str();
    if owner.is_boundary {
        if let Some(action) = installed_request_operation(source, owner.symbol, name) {
            return Some(BuildBoundaryClassification::Request(Ok(action)));
        }
        if let Some(action) = installed_filesystem_operation(source, owner.symbol, name) {
            return Some(BuildBoundaryClassification::Filesystem(Ok(action)));
        }
    }
    if is_installed_launcher(source, owner.symbol, name) {
        return Some(BuildBoundaryClassification::Request(Ok(
            TerminalBuildRequestOperation::LaunchProgram,
        )));
    }
    let protocol =
        |name| owner.is_boundary && is_build_protocol(&source.symbols, owner.symbol, name);
    if protocol(SELECTION_PROTOCOL) {
        Some(BuildBoundaryClassification::Selection(name.to_owned()))
    } else if protocol("BuildRequestOperations") {
        Some(BuildBoundaryClassification::Request(
            request_operation(name).map_err(str::to_owned),
        ))
    } else if protocol("BuildFilesystemOperations") {
        Some(BuildBoundaryClassification::Filesystem(
            filesystem_operation(name).map_err(str::to_owned),
        ))
    } else if protocol("BuildProductOperations") {
        Some(BuildBoundaryClassification::ProductQuery(
            query_operation(name).map_err(str::to_owned),
        ))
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
    let mut context = TypedTreesCompanionsContext::new(
        accepted.source().as_ref(),
        &accepted.correspondence().records,
    );
    produce_with_context(
        accepted.closure().elaboration(),
        accepted.correspondence(),
        module,
        &mut context,
    )
}

pub(crate) fn produce_with_context(
    elaboration: &terminal_check_tables::program::Elaboration,
    correspondence: &lowered_source_publication::SourceFormCorrespondence,
    module: &TerminalModule,
    source: &mut dyn BuildCompanionsSourceContext,
) -> Result<BuildCompanions, Diagnostic> {
    let mut companions = BuildCompanions::default();
    let mut retention = CompanionRetentionIndex::default();
    capture_declared_inputs(elaboration, module, &mut companions, &mut retention, source)?;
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
    let mut protocols: arena::IdTable<
        BoundaryMachineId,
        (SymbolHandle, Option<Option<BuildBoundaryClassification>>),
    > = elaboration.boundaries.map(|_, &symbol| (symbol, None));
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
            let Some(protocol) = cached
                .get_or_insert_with(|| source.classify_boundary(*symbol))
                .as_ref()
            else {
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
                BuildBoundaryClassification::Selection(name) => {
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
                        .build_selection_call(designated.request)
                        .ok_or_else(|| refused("a Build selection lost its designated operands"))?;
                    if name.as_str() != selection.operation.requirement_name() {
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
                            selecting_machine: Some(source.authored_machine_span(selecting)?),
                            static_environment: applied_environment(
                                source,
                                selecting,
                                &request.operands,
                            )?,
                            result_shape: Some(result_shape),
                        });
                        continue;
                    }
                    let row = binding(
                        elaboration,
                        correspondence,
                        source,
                        module,
                        site,
                        &mut shapes,
                        designated,
                        &selection,
                    )?;
                    if row.action == TerminalBuildBindingOperation::BindNative {
                        let BuildSelectionRequest::Declaration(request) = &row.request else {
                            return Err(refused(
                                "a native Build binding lost its requirement request",
                            ));
                        };
                        let selecting_span = row.selecting_machine.ok_or_else(|| {
                            refused("a native Build binding lost its selecting machine")
                        })?;
                        let author = source.resolve_native_request_author(selecting_span)?;
                        let root = match elaboration.module.entry {
                            Some(terminal_psi::TargetMachineCallable::Machine(root)) => {
                                elaboration.machines.get(root).copied()
                            }
                            _ => None,
                        }
                        .ok_or_else(|| refused("a native Build binding has no exact Build root"))?;
                        let formation =
                            source.form_native_binding(author, Some(root), Arc::clone(request))?;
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
                BuildBoundaryClassification::Request(action) => {
                    companions.requests.push(TerminalBuildRequestCall {
                        site,
                        action: action
                            .as_ref()
                            .copied()
                            .map_err(|name| unknown("BuildRequestOperations", name))?,
                    });
                }
                BuildBoundaryClassification::Filesystem(action) => {
                    companions.filesystem.push(TerminalBuildFilesystemCall {
                        site,
                        action: action
                            .as_ref()
                            .copied()
                            .map_err(|name| unknown("BuildFilesystemOperations", name))?,
                    });
                }
                BuildBoundaryClassification::ProductQuery(action) => {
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
                        action: action
                            .as_ref()
                            .copied()
                            .map_err(|name| unknown("BuildProductOperations", name))?,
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
    elaboration: &terminal_check_tables::program::Elaboration,
    correspondence: &lowered_source_publication::SourceFormCorrespondence,
    source: &dyn BuildCompanionsSourceContext,
    module: &TerminalModule,
    site: BuildCallSite,
    shapes: &mut Option<NativeLocatorShapes>,
    designated: &lowered_source_publication::DesignatedOperands,
    selection: &BuildSelectionCallSummary,
) -> Result<TerminalBuildBindingCall, Diagnostic> {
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
        Some(source.authored_machine_span(selecting)?)
    } else {
        None
    };
    let static_environment = applied_environment(source, selecting, request.designated_operands())?;
    let operand = match action {
        TerminalBuildBindingOperation::BindNative => {
            Some(TerminalBuildBindingOperand::NativeLocator(native_locator(
                correspondence,
                source,
                site.boundary,
                module,
                shapes,
            )?))
        }
        TerminalBuildBindingOperation::ExportNative => {
            Some(TerminalBuildBindingOperand::NativeLocator(
                native_export_locator(correspondence, source, site.boundary, module, shapes)?,
            ))
        }
        TerminalBuildBindingOperation::SelectProviderOption
        | TerminalBuildBindingOperation::SelectProvider => Some(provider_option(
            correspondence,
            source,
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
    source: &dyn BuildCompanionsSourceContext,
    selecting: SymbolHandle,
    operands: &[crate::declaration_selection::ProductDeclarationOperand],
) -> Result<
    Option<Arc<crate::declaration_selection::product_operands::ProductStaticEnvironment>>,
    Diagnostic,
> {
    if operands.iter().any(|operand| operand.application.is_some()) {
        source.capture_static_environment(selecting)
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
    elaboration: &terminal_check_tables::program::Elaboration,
    module: &TerminalModule,
    companions: &mut BuildCompanions,
    retention: &mut CompanionRetentionIndex,
    source: &mut dyn BuildCompanionsSourceContext,
) -> Result<(), Diagnostic> {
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
    for occurrence in source.declared_selections_in_machines(&selected) {
        let declaration = occurrence.request;
        retention.retain_unique_declaration(&mut companions.declarations, &declaration);
        if declaration.operation != BuildOperation::NativeBinding {
            continue;
        }
        let formation = source.form_native_binding(occurrence.machine, root, declaration)?;
        retention.insert_checked_native_formation(&mut companions.native_formations, formation)?;
    }
    Ok(())
}

/// Resolve the evaluated option from its concrete prelude declaration. A named
/// target may be followed by a composition mode or an issued group loan.
fn provider_option(
    correspondence: &lowered_source_publication::SourceFormCorrespondence,
    source: &dyn BuildCompanionsSourceContext,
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
            let mut owners = correspondence
                .records
                .iter()
                .filter(|row| row.record == referent);
            if owners.next().is_some_and(|owner| {
                source.build_prelude_operand_kind(owner.declaration)
                    == Some(BuildPreludeOperandKind::TestGroupSettings)
            }) && owners.next().is_none()
            {
                return Ok(TerminalBuildBindingOperand::TestGroup { referent });
            }
            return Err(refused(expected));
        }
    }
    let record = owned_binding_operand(correspondence, boundary, module, expected)?;
    let structural_type = record.record;
    let operand_kind = source.build_prelude_operand_kind(record.declaration);
    if !matches!(
        operand_kind,
        Some(BuildPreludeOperandKind::CompositionMode) | Some(BuildPreludeOperandKind::BuildTarget)
    ) || (targeted && operand_kind == Some(BuildPreludeOperandKind::BuildTarget))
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
            let choice = match (operand_kind, case_name) {
                (Some(BuildPreludeOperandKind::CompositionMode), "Fused") => {
                    Some(ProviderSelectionOption::Mode(CompositionMode::Fused))
                }
                (Some(BuildPreludeOperandKind::CompositionMode), "Independent") => {
                    Some(ProviderSelectionOption::Mode(CompositionMode::Independent))
                }
                (Some(BuildPreludeOperandKind::BuildTarget), target) => ProductTarget::ALL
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
    correspondence: &'a lowered_source_publication::SourceFormCorrespondence,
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
    let mut sources = correspondence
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
    correspondence: &lowered_source_publication::SourceFormCorrespondence,
    source: &dyn BuildCompanionsSourceContext,
    boundary: BoundaryMachineId,
    module: &TerminalModule,
    shapes: &mut Option<NativeLocatorShapes>,
) -> Result<TerminalBuildNativeLocator, Diagnostic> {
    let record = owned_binding_operand(
        correspondence,
        boundary,
        module,
        "native binding requires one owned structural locator",
    )?;
    let kind = source.classify_native_locator(record.record, record.declaration)?;
    let shape = collect_shape(module, record.record, ensure_shapes(module, shapes)?)?;
    Ok(TerminalBuildNativeLocator {
        structural_type: record.record,
        kind,
        shape,
    })
}

fn native_export_locator(
    correspondence: &lowered_source_publication::SourceFormCorrespondence,
    source: &dyn BuildCompanionsSourceContext,
    boundary: BoundaryMachineId,
    module: &TerminalModule,
    shapes: &mut Option<NativeLocatorShapes>,
) -> Result<TerminalBuildNativeLocator, Diagnostic> {
    let record = owned_binding_operand(
        correspondence,
        boundary,
        module,
        "native export requires one owned structural ForeignExport locator",
    )?;
    let kind = source.classify_native_export_locator(record.record, record.declaration)?;
    let shape = collect_shape(module, record.record, ensure_shapes(module, shapes)?)?;
    Ok(TerminalBuildNativeLocator {
        structural_type: record.record,
        kind,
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

    #[test]
    fn produce_with_context_works_without_frozen_typed_trees() {
        use super::{
            BuildBoundaryClassification, BuildCompanionsSourceContext, BuildPreludeOperandKind,
            BuildSelectionCallSummary, DeclaredBuildSelectionOccurrence,
            SourceFreeBuildCompanionsContext, produce_with_context,
        };
        use crate::BuildCallSite;
        use semantic_vocabulary::{
            BlockId, BoundaryMachineId, ContractId, EdgeId, MachineId, OperationId,
        };
        use terminal_psi::{
            Block, Operation, OperationKind, OperationResult, TerminalModule, Terminator,
        };

        struct StaticRequestContext {
            boundary_symbol: symbols::SymbolHandle,
        }

        impl BuildCompanionsSourceContext for StaticRequestContext {
            fn classify_boundary(
                &self,
                symbol: symbols::SymbolHandle,
            ) -> Option<BuildBoundaryClassification> {
                (symbol == self.boundary_symbol).then_some(BuildBoundaryClassification::Request(
                    Ok(TerminalBuildRequestOperation::ExtendWorkspace),
                ))
            }

            fn build_selection_call(
                &self,
                _request: arena::Handle<crate::source_state::expression::BuildSelectionCall>,
            ) -> Option<BuildSelectionCallSummary> {
                None
            }

            fn authored_machine_span(
                &self,
                _machine: symbols::SymbolHandle,
            ) -> Result<source_text::SourceSpan, diagnostics::Diagnostic> {
                Err(super::refused("unused"))
            }

            fn capture_static_environment(
                &self,
                _selecting: symbols::SymbolHandle,
            ) -> Result<
                Option<
                    std::sync::Arc<
                        crate::declaration_selection::product_operands::ProductStaticEnvironment,
                    >,
                >,
                diagnostics::Diagnostic,
            > {
                Ok(None)
            }

            fn resolve_native_request_author(
                &mut self,
                _selecting_span: source_text::SourceSpan,
            ) -> Result<symbols::SymbolHandle, diagnostics::Diagnostic> {
                Err(super::refused("unused"))
            }

            fn form_native_binding(
                &mut self,
                _author: symbols::SymbolHandle,
                _root: Option<symbols::SymbolHandle>,
                _request: std::sync::Arc<crate::declaration_selection::ProductDeclarationRequest>,
            ) -> Result<crate::declaration_selection::NativeBindingFormation, diagnostics::Diagnostic>
            {
                Err(super::refused("unused"))
            }

            fn declared_selections_in_machines(
                &self,
                _selected_machines: &arena::HandleSet<symbols::Symbol>,
            ) -> Vec<DeclaredBuildSelectionOccurrence> {
                Vec::new()
            }

            fn build_prelude_operand_kind(
                &self,
                _declaration: symbols::SymbolHandle,
            ) -> Option<BuildPreludeOperandKind> {
                None
            }

            fn classify_native_locator(
                &self,
                _record: StructuralTypeId,
                _declaration: symbols::SymbolHandle,
            ) -> Result<crate::TerminalBuildNativeLocatorKind, diagnostics::Diagnostic>
            {
                Err(super::refused("unused"))
            }

            fn classify_native_export_locator(
                &self,
                _record: StructuralTypeId,
                _declaration: symbols::SymbolHandle,
            ) -> Result<crate::TerminalBuildNativeLocatorKind, diagnostics::Diagnostic>
            {
                Err(super::refused("unused"))
            }
        }

        let machine_id = MachineId::new(1).unwrap();
        let boundary_id = BoundaryMachineId::new(1).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let op_id = OperationId::new(1).unwrap();
        let contract_id = ContractId::new(1).unwrap();
        let edge_id = EdgeId::new(1).unwrap();
        let boundary_symbol = symbols::SymbolHandle::from_parts(7, 1);

        let mut module = TerminalModule::declarations();
        let mut machine = crate::empty_test_machine(machine_id, block_id, contract_id);
        let mut block = Block::plain(
            block_id,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: edge_id,
                cleanup_actions: Vec::new(),
            },
        );
        block.operations.push(Operation::unsuspended(
            op_id,
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: boundary_id,
                arguments: Vec::new(),
                structural_arguments: Vec::new(),
                completion_receipts: Vec::new(),
                requirement_obligations: Vec::new(),
            },
        ));
        machine.blocks.push(block);
        module.machines.push(machine);

        let mut elaboration = crate::empty_test_elaboration(module.clone());
        let pushed_boundary = elaboration.boundaries.push(boundary_symbol);
        assert_eq!(pushed_boundary, boundary_id);
        let correspondence = lowered_source_publication::SourceFormCorrespondence::default();

        // Source-free default context produces empty companions when no boundary classifies.
        let empty = produce_with_context(
            &elaboration,
            &correspondence,
            &module,
            &mut SourceFreeBuildCompanionsContext,
        )
        .expect("source-free companions should succeed with no classified boundaries");
        assert!(empty.requests.is_empty());

        // Static summary context classifies and emits the request call without FrozenTypedTrees.
        let mut static_context = StaticRequestContext { boundary_symbol };
        let companions =
            produce_with_context(&elaboration, &correspondence, &module, &mut static_context)
                .expect("static companions context must succeed without FrozenTypedTrees");
        assert_eq!(companions.requests.len(), 1);
        assert_eq!(
            companions.requests[0].site,
            BuildCallSite {
                machine: machine_id,
                operation: op_id,
                boundary: boundary_id,
            }
        );
        assert_eq!(
            companions.requests[0].action,
            TerminalBuildRequestOperation::ExtendWorkspace
        );
    }

    #[test]
    fn side_table_build_companions_context_resolves_tables_and_fails_closed() {
        use super::{
            BuildBoundaryClassification, BuildCompanionsSourceContext, BuildPreludeOperandKind,
            SideTableBuildCompanionsContext,
        };
        use crate::TerminalBuildNativeLocatorKind;
        use semantic_vocabulary::StructuralTypeId;
        use symbols::SymbolHandle;

        let boundary_symbol = SymbolHandle::from_parts(10, 1);
        let machine_symbol = SymbolHandle::from_parts(11, 1);
        let target_symbol = SymbolHandle::from_parts(12, 1);
        let unknown_symbol = SymbolHandle::from_parts(99, 1);
        let record_id = StructuralTypeId::new(1).unwrap();
        let span =
            source_text::SourceSpan::new(source_text::SourceId(1), source_text::Span::new(0, 8));

        let mut context = SideTableBuildCompanionsContext {
            boundaries: vec![(
                boundary_symbol,
                BuildBoundaryClassification::Request(Ok(
                    TerminalBuildRequestOperation::ExtendWorkspace,
                )),
            )],
            machine_spans: vec![(machine_symbol, span)],
            static_environments: vec![(machine_symbol, None)],
            native_request_authors: vec![(span, machine_symbol)],
            prelude_operands: vec![(target_symbol, BuildPreludeOperandKind::BuildTarget)],
            native_locators: vec![(
                (record_id, target_symbol),
                TerminalBuildNativeLocatorKind::FunctionFieldBinding,
            )],
            ..Default::default()
        };

        assert_eq!(
            context.classify_boundary(boundary_symbol),
            Some(BuildBoundaryClassification::Request(Ok(
                TerminalBuildRequestOperation::ExtendWorkspace
            )))
        );
        assert_eq!(context.classify_boundary(unknown_symbol), None);
        assert_eq!(context.authored_machine_span(machine_symbol).unwrap(), span);
        assert!(context.authored_machine_span(unknown_symbol).is_err());
        assert!(
            context
                .capture_static_environment(machine_symbol)
                .unwrap()
                .is_none()
        );
        assert!(context.capture_static_environment(unknown_symbol).is_err());
        assert_eq!(
            context.resolve_native_request_author(span).unwrap(),
            machine_symbol
        );
        assert!(
            context
                .resolve_native_request_author(source_text::SourceSpan::default())
                .is_err()
        );
        assert_eq!(
            context.build_prelude_operand_kind(target_symbol),
            Some(BuildPreludeOperandKind::BuildTarget)
        );
        assert_eq!(context.build_prelude_operand_kind(unknown_symbol), None);
        assert_eq!(
            context
                .classify_native_locator(record_id, target_symbol)
                .unwrap(),
            TerminalBuildNativeLocatorKind::FunctionFieldBinding
        );
        assert!(
            context
                .classify_native_locator(record_id, unknown_symbol)
                .is_err()
        );
        assert!(
            context
                .classify_native_export_locator(record_id, target_symbol)
                .is_err()
        );
    }
}
