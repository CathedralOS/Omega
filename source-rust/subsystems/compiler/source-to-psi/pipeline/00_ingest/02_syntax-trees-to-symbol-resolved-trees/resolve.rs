//! Resolve parsed declarations and retain their pending machine bodies. Generated
//! and authored extensions use the same declaration index and body completion.

use crate::declarations::declaration_selection::ConstantSelection;
use crate::declarations::machine_equations::required;
use crate::declarations::machine_equations::resolve_completing_calls;
use crate::declarations::machine_equations::validate_declarations;
use crate::deferred_bodies::DeferredResolvedFrontier;
use crate::generated_source::{DeferredResolvedExtension, ExtensionRequest};
use crate::lowering::lowerer::Lowerer;
use crate::lowering::mathematical::lower_mathematical_definitions;
use crate::names::domain_attachments::resolve_machine_domain_homes;
use crate::names::type_predicates::retain_operands;
use crate::selections::conformance_blocks::route_conformance_requirement_calls;
use crate::selections::conformance_blocks::route_named_implementation_calls;
use crate::selections::machine_token_bindings::reject_duplicate_direct_token_bindings;
use crate::source_inputs::SourceMap;
use crate::source_resolved::SymbolResolvedTrees;
use crate::{constants, declarations, lowering, selections};
use diagnostics::Diagnostic;
use std::mem::take;
use std::sync::Arc;
use symbols::SymbolHandle;
use syntax_trees::SyntaxTrees;

mod sealed {
    use diagnostics::Diagnostic;

    pub trait ResolutionInputSealed {
        type Output;

        fn resolve(self) -> Result<Self::Output, Vec<Diagnostic>>;
    }
}

/// Sealed input contract for Stage 02's single resolution entry point [`resolve`].
pub trait ResolutionInput: sealed::ResolutionInputSealed {}

/// Resolve parsed syntax into a deferred symbol-resolved frontier or an appended
/// source extension.
pub fn resolve<R: ResolutionInput>(request: R) -> Result<R::Output, Vec<diagnostics::Diagnostic>> {
    request.resolve()
}

impl sealed::ResolutionInputSealed for ResolutionRequest {
    type Output = DeferredResolvedFrontier;

    fn resolve(self) -> Result<Self::Output, Vec<diagnostics::Diagnostic>> {
        resolve_deferred(self)
    }
}
impl ResolutionInput for ResolutionRequest {}

impl sealed::ResolutionInputSealed for EntryFileResolution<'_> {
    type Output = DeferredResolvedFrontier;

    fn resolve(self) -> Result<Self::Output, Vec<diagnostics::Diagnostic>> {
        resolve_deferred_with_entry_files(self.request, self.entry_files)
    }
}
impl ResolutionInput for EntryFileResolution<'_> {}

impl sealed::ResolutionInputSealed for ExtensionRequest {
    type Output = DeferredResolvedExtension;

    fn resolve(self) -> Result<Self::Output, Vec<diagnostics::Diagnostic>> {
        crate::generated_source::resolve_deferred_extension(self)
    }
}
impl ResolutionInput for ExtensionRequest {}

/// Resolve every name and complete every machine body in the forest.
#[cfg(any(test, feature = "test-support"))]
pub fn resolve_complete(
    request: ResolutionRequest,
) -> Result<SymbolResolvedTrees, Vec<Diagnostic>> {
    resolve_deferred(request)?.into_complete_trees()
}

/*
    One syntax forest and the custody it resolves under.

    The forest arrives by value: preparation
    rewrites syntax to syntax before any symbol exists, and only the rewritten
    forest carries the declarations the symbol table assigns identities to.
    Taking ownership keeps that rewrite from being paid for with a copy of the
    whole program and keeps orchestration code from retaining the unprepared
    sibling as if a later stage could still read it.
*/
pub struct ResolutionRequest {
    pub syntax: SyntaxTrees,
    /*
        Source custody for visibility and stratum checks. A source-free forest
        has none, and those checks stay permissive for it.
    */
    pub sources: Option<Arc<SourceMap>>,
    pub top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    /*
        Immutable declarations selected by this source activation. Early probes
        and complete resolution use the same namespace and executable bodies;
        retaining source coordinates alone cannot supply either.
    */
    pub retained_base: Option<Arc<SymbolResolvedTrees>>,
}

impl ResolutionRequest {
    /* A source-free forest with no scoped top-level bindings. */
    #[cfg(any(test, feature = "test-support"))]
    pub fn new(syntax: SyntaxTrees) -> Self {
        Self {
            syntax,
            sources: None,
            top_level_bindings: Vec::new(),
            retained_base: None,
        }
    }
}

/// Resolve declarations and eagerly complete bodies owned by the selected
/// entry files into the first resolved frontier, before any consumer retains
/// it as a predecessor.
pub struct EntryFileResolution<'a> {
    pub request: ResolutionRequest,
    pub entry_files: &'a [source_text::SourceId],
}

/*
    Index declarations without granting their implementations execution. The
    returned owner retains the exact prepared source for subsequent body demand.
*/
pub(crate) fn resolve_deferred(
    request: ResolutionRequest,
) -> Result<DeferredResolvedFrontier, Vec<Diagnostic>> {
    resolve_deferred_with_entry_files(request, &[])
}

/// Resolve declarations and the bodies whose authors are already known to
/// the handoff. Both enter the first resolved frontier, before any consumer
/// can retain it as a predecessor.
pub(crate) fn resolve_deferred_with_entry_files(
    request: ResolutionRequest,
    entry_files: &[source_text::SourceId],
) -> Result<DeferredResolvedFrontier, Vec<Diagnostic>> {
    if let Some(sources) = request.sources.as_deref() {
        sources.validate_logical_filenames().map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidImport),
            ]
        })?;
    }
    let ResolutionRequest {
        syntax,
        sources,
        top_level_bindings: bindings,
        retained_base: base,
    } = request;
    let prepared = declarations::prepare(syntax, sources.clone(), bindings.clone(), base.clone())?;
    let selection = prepared.constant_selection;
    validate_declarations(&prepared.syntax, Some(&selection))?;
    let mut syntax = Arc::new(prepared.syntax);
    let completes_equations = required(&syntax, base.as_deref());
    let initial_counts = base.is_none().then(|| {
        (
            syntax.root_item_count(),
            syntax.expressions.expression_count() / 4,
            syntax.statements.statement_count() / 8,
            syntax.statements.transition_target_count() / 8,
            syntax.type_references.type_reference_count(),
            syntax.type_references.constraint_count(),
        )
    });
    let seed = |selection: ConstantSelection<'static>| -> Result<Lowerer, Vec<Diagnostic>> {
        let mut lowerer = Lowerer::new(sources.clone(), bindings.clone());
        lowerer.constant_selection = Some(selection);
        if let Some(base) = &base {
            lowerer.seed_resolved_base(Arc::clone(base))?;
        } else if let Some((
            root_items,
            expressions,
            statements,
            transition_targets,
            type_references,
            constraints,
        )) = initial_counts
        {
            lowerer.symbol_resolved_trees.reserve_for_syntax_counts(
                root_items,
                expressions,
                statements,
                transition_targets,
                type_references,
                constraints,
            );
            lowerer.pending_machine_bodies.reserve(root_items);
            lowerer.pending_authored_expressions.reserve(expressions);
        }
        lowerer.structural_type_equations_pending = false;
        if completes_equations {
            lowerer.equation_sources = Some(Default::default());
        }
        Ok(lowerer)
    };
    let run = |lowerer: &mut Lowerer, syntax: &SyntaxTrees| -> Result<(), Vec<Diagnostic>> {
        index_declarations(lowerer, syntax)?;
        if !entry_files.is_empty() {
            lowerer.sources.clone_from(&sources);
            lowerer
                .source_scoped_top_level_bindings
                .clone_from(&bindings);
            crate::deferred_bodies::complete_entry_files(lowerer, syntax, entry_files)?;
        }
        finish_resolution(lowerer, syntax, &[])
    };
    let lowerer = if completes_equations {
        resolve_completing_calls(&mut syntax, || seed(selection.clone()), run)?
    } else {
        let mut lowerer = seed(selection)?;
        run(&mut lowerer, &syntax)?;
        lowerer
    };
    index_deferred(syntax, lowerer, sources, bindings)
}

fn index_deferred(
    syntax: Arc<SyntaxTrees>,
    mut lowerer: Lowerer,
    sources: Option<Arc<SourceMap>>,
    bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
) -> Result<DeferredResolvedFrontier, Vec<Diagnostic>> {
    let pending = take(&mut lowerer.pending_machine_bodies);
    let pending_type_inputs =
        lowering::type_inputs::bind(&lowerer.symbol_resolved_trees, &lowerer.pending_type_inputs)?;
    let selection = lowerer.take_constant_selection()?;
    let hoist_counter = lowerer.hoist_counter;
    let const_resolution_mode = lowerer.const_resolution_mode;
    let structural_type_equations_pending = lowerer.structural_type_equations_pending;
    let equation_sources = lowerer.equation_sources.take().map(|mut sources| {
        sources.expressions.clear();
        sources.statements.clear();
        sources
    });
    let supplied_operand_owners = take(&mut lowerer.supplied_operand_owners);
    let declaration_inputs = take(&mut lowerer.declaration_inputs);
    let declaration_scopes =
        crate::names::scopes::RetainedDeclarationScopes(lowerer.declaration_scopes.take());
    Ok(DeferredResolvedFrontier {
        syntax,
        trees: Arc::new(lowerer.into_trees()),
        pending,
        pending_type_inputs,
        supplied_operand_owners,
        declaration_inputs,
        selection,
        sources,
        bindings,
        hoist_counter,
        const_resolution_mode,
        structural_type_equations_pending,
        equation_sources,
        declaration_scopes,
    })
}

pub(crate) fn index_declarations(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
) -> Result<(), Vec<Diagnostic>> {
    lowerer.defer_machine_bodies = true;
    lowering::lower_items(lowerer, syntax)?;
    lower_mathematical_definitions(lowerer, syntax)?;
    crate::names::assign_declarations(lowerer, syntax)
}

/*
    One normalization route for new declarations and completed implementations.
    Source activation can shrink roots while retaining backing coordinates;
    rebuilding those tables would move the typed continuation's ledger frontier.
    Exact completed owners append their newly available bodies beside that prefix.
*/
pub(crate) fn finish_resolution(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
    completed_machines: &[SymbolHandle],
) -> Result<(), Vec<Diagnostic>> {
    let seed = lowerer.seed;
    let first_signature_contract = lowerer.seed_storage().signature_contracts;
    let pure_body = settle_resolution(lowerer, syntax)?;
    let mut completed_machines = completed_machines.to_vec();
    completed_machines.extend_from_slice(&lowerer.completed_machines);
    let mut completed_keys = completed_machines
        .iter()
        .map(|symbol| symbol_key(*symbol))
        .collect::<Vec<_>>();
    completed_keys.sort_unstable();
    let first_machine = seed.map_or(0, |seed| seed.roots.machines);
    let machines = lowerer
        .symbol_resolved_trees
        .machines
        .iter()
        .enumerate()
        .filter(|(ordinal, machine)| {
            *ordinal >= first_machine
                || completed_keys
                    .binary_search(&symbol_key(machine.symbol))
                    .is_ok()
        })
        .map(|(_, machine)| machine.symbol)
        .collect::<Vec<_>>();
    match seed {
        Some(seed) => lowerer
            .symbol_resolved_trees
            .append_completed_body_tables(seed.table_append_frontier(), &completed_machines),
        None => lowerer.symbol_resolved_trees.rebuild_tables(),
    }
    let headers_rewalked = !pure_body || lowerer.added_body_states;
    finish_resolved_tables(
        lowerer,
        &machines,
        headers_rewalked,
        first_signature_contract,
    )?;
    selections::callable_inference::infer(
        &mut lowerer.symbol_resolved_trees,
        &lowerer.pending_callable_types,
    )?;
    lowerer.pending_callable_types.clear();
    Ok(())
}

/*
    Shared name, obligation and declaration settlement precedes both complete
    table normalization and append-only authored implementation completion.
*/
pub(crate) fn settle_resolution(
    lowerer: &mut Lowerer,
    syntax: &SyntaxTrees,
) -> Result<bool, Vec<Diagnostic>> {
    crate::deferred_bodies::complete_callable_type_dependencies(lowerer, syntax)?;
    constants::finalize_const_declarations(
        syntax,
        &mut lowerer.symbol_resolved_trees,
        &lowerer.pending_const_declarations,
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    crate::deferred_bodies::complete_initializer_receipt_dependencies(lowerer, syntax)?;
    let pure_body = lowerer.is_pure_body_completion();
    if !pure_body {
        resolve_machine_domain_homes(&mut lowerer.symbol_resolved_trees)?;
    }
    constants::finalize(lowerer)?;
    selections::finalize_authored_selections(lowerer)?;
    let expressions = lowerer
        .pending_authored_expressions
        .iter()
        .map(|pending| pending.expression)
        .collect::<Vec<_>>();
    retain_operands(&mut lowerer.symbol_resolved_trees, &expressions)?;

    constants::finalize_operator_obligations(lowerer)?;
    selections::finalize(lowerer)?;
    if !pure_body {
        reject_duplicate_direct_token_bindings(&mut lowerer.symbol_resolved_trees)?;
        crate::names::member_namespaces::reject_member_collisions(&lowerer.symbol_resolved_trees)?;
        crate::names::public_interfaces::reject_private_types_in_public_signatures(
            &lowerer.symbol_resolved_trees,
        )?;
    }
    Ok(pure_body)
}

pub(crate) fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

pub(crate) struct SelectedMachines(Vec<(u32, u32)>);

impl SelectedMachines {
    pub(crate) fn new(machines: &[SymbolHandle]) -> Self {
        let mut keys = machines.iter().copied().map(symbol_key).collect::<Vec<_>>();
        keys.sort_unstable();
        Self(keys)
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn contains(&self, symbol: SymbolHandle) -> bool {
        self.0.binary_search(&symbol_key(symbol)).is_ok()
    }
}

pub(crate) fn finish_resolved_tables(
    lowerer: &mut Lowerer,
    machines: &[SymbolHandle],
    headers_rewalked: bool,
    first_signature_contract: usize,
) -> Result<(), Vec<Diagnostic>> {
    let work = SelectedMachines::new(machines);
    route_conformance_requirement_calls(
        &mut lowerer.symbol_resolved_trees,
        &work,
        headers_rewalked,
    )?;
    route_named_implementation_calls(
        &mut lowerer.symbol_resolved_trees,
        &work,
        headers_rewalked,
        first_signature_contract,
    );
    crate::names::recursive_tail_calls::normalize(
        &mut lowerer.symbol_resolved_trees,
        machines,
        lowerer.declaration_scopes.as_deref(),
    );
    Ok(())
}
