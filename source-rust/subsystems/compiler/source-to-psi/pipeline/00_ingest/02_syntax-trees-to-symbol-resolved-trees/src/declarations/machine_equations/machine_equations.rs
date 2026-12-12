/*
    Closed machine applications discharge the same structural equations as data.

    Ordinary provisional resolution supplies exact selected declaration handles.
    The lowering pass records private source links while producing those handles;
    source coordinates and leaf spellings never reconstruct call identity. This
    preparation route combines fixed static arguments with declaration-backed
    ordinary argument/result types before solving structural equations. It never
    observes initializer contents or flow bounds. Open applications remain
    obligations and reject rather than entering later inference unchecked.
    Selected scalar constants share declaration canonicalization across direct
    and nested arguments. Nested constructor slots consume the selected declared
    carrier before scalar normalization erases it; direct arguments retain their
    authored syntax for the ordinary immutable static-argument checker.
*/

use super::{
    declaration_selection::ConstantSelection,
    type_equations::{self, EquationTemplate},
};
use crate::source_resolved::SymbolResolvedTrees;
use crate::tables::syntax_items;
use crate::tables::syntax_type_references;
use application_identity::const_value::{CanonicalConstValue, DecodedCanonicalConstValue};
use arena::Handle;
use diagnostics::Diagnostic;
use numeric_literals::{IntegerLiteral, IntegerRadix};
use syntax_trees::identifier::JoinedSyntaxPath;
use syntax_trees::{
    SyntaxTrees,
    expression::StaticMachineArgument,
    item::{Machine, TypeParameterKind},
    types::{TypeReferenceHandle, TypeReferenceNode},
};

#[path = "argument_types/argument_types.rs"]
mod argument_types;
mod completion;
use super::generic_data::canonicalize_selected_declared_const_definition;
use super::generic_data::closed_argument_identity;
use crate::lowering::lowerer::{ConstResolutionMode, Lowerer};
use crate::source_resolved::expression::ExpressionHandle;
use crate::source_resolved::expression::ExpressionNode;
use crate::source_resolved::statement::Statement;
use crate::source_resolved::types::TypeConstraint;
pub(crate) use argument_types::DeclaredTypeOrigin;
use argument_types::call_constraints;
use completion::complete_arguments;
use numerics::arithmetic::ArithmeticDomain;
use std::iter::once;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::ItemHandle;
use syntax_trees::statement::StatementHandle;
use syntax_trees::statement::StatementNode;
use type_equations::const_binder_envelope;

#[derive(Debug, Clone, Default, record_storage::Record)]
pub(crate) struct SourceLinks {
    pub(crate) declared_types: Vec<(DeclaredTypeOrigin, TypeReferenceHandle)>,
    pub(crate) declarations: Vec<(usize, Machine)>,
    pub(crate) data_declarations: Vec<(ItemHandle, usize)>,
    pub(crate) expressions: Vec<(syntax_trees::expression::ExpressionHandle, ExpressionHandle)>,
    pub(crate) statements: Vec<(StatementHandle, Handle<Statement>)>,
}

impl SourceLinks {
    pub(crate) fn same_syntax(
        &self,
        other: &Self,
        left: &syntax_trees::SyntaxTextOwner,
        right: &syntax_trees::SyntaxTextOwner,
    ) -> bool {
        use syntax_trees::SyntaxEquivalent;
        let Self {
            declared_types,
            declarations,
            data_declarations,
            expressions,
            statements,
        } = self;
        *declared_types == other.declared_types
            && *data_declarations == other.data_declarations
            && *expressions == other.expressions
            && *statements == other.statements
            && declarations.same_syntax(&other.declarations, left, right)
    }
}

pub(crate) fn required(syntax: &SyntaxTrees, base: Option<&SymbolResolvedTrees>) -> bool {
    syntax.root_items().any(|item| {
        item.as_machine()
            .is_some_and(|machine| !requirement_equations(syntax, machine).is_empty())
    }) || base.is_some_and(|base| {
        base.machines
            .iter()
            .any(|machine| machine.has_structural_type_equations)
    })
}

/*
    Resolve a forest whose calls may omit arguments that the callee's
    `requires` equations recover, such as a call to
    `CompactBinary::packed_field` that leaves out `Element` and `N`.

    The ordinary pass runs first. Most forests that declare such a machine
    never call it with an omitted argument, so `complete` would neither
    rewrite nor refuse anything on that pass's output (`completion_needed`),
    and the pass is the result. Otherwise, and whenever the ordinary pass
    refuses the program, it is discarded and the provisional loop runs:
    resolve leniently in argument-selection mode, complete the selected calls
    in the syntax, repeat until completion adds no root, then resolve
    ordinarily. A program that needs completion, or that is refused, gets the
    same passes and diagnostics as the provisional route always gave it.

    `seed` creates a lowerer configured for the ordinary pass, recording
    equation source links; `run` lowers and settles the forest into it.
*/
pub(crate) fn resolve_completing_calls(
    syntax: &mut std::sync::Arc<SyntaxTrees>,
    seed: impl Fn() -> Result<Lowerer, Vec<Diagnostic>>,
    run: impl Fn(&mut Lowerer, &SyntaxTrees) -> Result<(), Vec<Diagnostic>>,
) -> Result<Lowerer, Vec<Diagnostic>> {
    let ordinary = |syntax: &SyntaxTrees, carriers: Vec<_>| {
        let mut lowerer = seed()?;
        if lowerer.seed.is_some() {
            // A deferred body can gain an integer type without adding any declarations.
            lowerer
                .symbol_resolved_trees
                .symbols
                .install_integer_types(carriers);
        }
        run(&mut lowerer, syntax)?;
        Ok::<_, Vec<Diagnostic>>(lowerer)
    };
    if let Ok(lowerer) = ordinary(syntax, Vec::new())
        && lowerer
            .equation_sources
            .as_ref()
            .is_some_and(|links| !completion_needed(syntax, &lowerer.symbol_resolved_trees, links))
    {
        return Ok(lowerer);
    }
    let first_completed_type = syntax.type_references.type_reference_count();
    loop {
        let mut provisional = seed()?;
        provisional.const_resolution_mode = ConstResolutionMode::ArgumentSelection;
        provisional.structural_type_equations_pending = true;
        provisional
            .equation_sources
            .get_or_insert_with(Default::default);
        run(&mut provisional, syntax)?;
        let selection = provisional.take_constant_selection()?;
        let links = provisional.equation_sources.take().unwrap_or_default();
        let before = syntax.root_item_handles().len();
        complete(
            std::sync::Arc::make_mut(syntax),
            &provisional.symbol_resolved_trees,
            &links,
            &selection,
        )?;
        if syntax.root_item_handles().len() == before {
            break;
        }
    }
    // Completion can close an indexed integer whose original width was a named constant.
    // Ordinary resolution must receive the same canonical carrier as a literal index.
    let carriers = super::integer_widths::normalize_from(
        std::sync::Arc::make_mut(syntax),
        first_completed_type,
    )?;
    ordinary(syntax, carriers)
}

/*
    The type equations among a machine's `requires` facts. Other facts remain
    ordinary entry obligations.
*/
pub(crate) fn machine_type_equations(
    syntax: &SyntaxTrees,
    machine: &Machine,
) -> Vec<type_equations::TypeEquation> {
    if machine.type_parameters.is_empty() {
        return Vec::new();
    }
    let requirements = syntax.items.requirement_facts(machine.contracts);
    if requirements.is_empty() {
        return Vec::new();
    }
    type_equations::classify_machine_equations(
        syntax,
        syntax.items.type_parameters(machine.type_parameters),
        &machine.lifetime_parameters,
        &requirements,
    )
}

pub(crate) fn validate_declarations(
    syntax: &SyntaxTrees,
    selection: Option<&ConstantSelection<'_>>,
) -> Result<(), Vec<Diagnostic>> {
    for item in syntax.root_items() {
        let Some(machine) = item.as_machine() else {
            continue;
        };
        if machine.type_parameters.is_empty() {
            continue;
        }
        let requirements = syntax.items.requirement_facts(machine.contracts);
        if requirements.is_empty() {
            continue;
        }
        let parameters = syntax.items.type_parameters(machine.type_parameters);
        let classified = type_equations::classify_type_equations(syntax, parameters, &requirements);
        if classified.is_empty() {
            continue;
        }
        let binders = parameters
            .iter()
            .map(|parameter| &parameter.name)
            .chain(&machine.lifetime_parameters)
            .map(|name| name.as_str(syntax).to_owned())
            .collect::<Vec<_>>();
        let disallow_recovery = machine.spelling.is_some() || !machine.satisfies.is_empty();
        let mut first_kind_error = None;
        for equation in &classified {
            if !equation.defines_structure(syntax, &binders) {
                continue;
            }
            if disallow_recovery && equation.requires_argument_recovery() {
                return Err(vec![
                    Diagnostic::error("machine structural equations currently require explicit calls; operator and conformance supplies retain undisclosed equations")
                        .with_source_span(machine.name.source_span())
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::UnsolvedStructuralEquationSelection,
                        ),
                ]);
            }
            if first_kind_error.is_none()
                && let Err(error) = equation.validate_kind("machine")
            {
                first_kind_error = Some(error);
            }
        }
        if let Some(error) = first_kind_error {
            return Err(vec![error]);
        }
        for equation in &classified {
            equation
                .reject_unclosed_names(syntax, selection)
                .map_err(|error| {
                    let mut diagnostic = Diagnostic::error(format!(
                        "generic machine `{}` {}",
                        machine.name.as_str(syntax),
                        error.message
                    ));
                    if let Some(span) = error.source_span {
                        diagnostic = diagnostic.with_source_span(span);
                    }
                    if let Some(kind) = error.refusal_kind {
                        diagnostic = diagnostic.with_refusal_kind(kind);
                    } else {
                        diagnostic = diagnostic.with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::StructuralEquationConflict,
                        );
                    }
                    vec![diagnostic]
                })?;
        }
    }
    Ok(())
}

fn selected_machine(trees: &SymbolResolvedTrees, symbol: symbols::SymbolHandle) -> Option<usize> {
    let declaration = trees.symbols.get(symbol);
    let owner = match declaration.kind {
        symbols::SymbolKind::Machine => symbol,
        symbols::SymbolKind::State => declaration.parent,
        _ => return None,
    };
    trees
        .machines
        .iter()
        .position(|machine| machine.symbol == owner)
}

/*
    The read-only half of `complete`: which selected calls it rewrites and
    which selections it refuses. `complete` and `completion_needed` share it,
    so the ordinary pass can be accepted only where completion would neither
    rewrite nor refuse anything.
*/
struct CompletionScan {
    binders: BinderClosures,
    call_callees: Vec<ExpressionHandle>,
    machine_by_symbol: Vec<Option<u32>>,
    declares_recovery: Vec<bool>,
}

impl CompletionScan {
    fn new(
        syntax: &SyntaxTrees,
        trees: &SymbolResolvedTrees,
        sources: &SourceLinks,
    ) -> Result<Option<Self>, Vec<Diagnostic>> {
        let mut declares_recovery: Vec<bool> = trees
            .machines
            .iter()
            .map(|machine| machine.has_structural_type_equations)
            .collect();
        for (declaration, machine) in &sources.declarations {
            if let Some(slot) = declares_recovery.get_mut(*declaration)
                && !*slot
                && requirement_equations(syntax, machine)
                    .iter()
                    .any(type_equations::TypeEquation::requires_argument_recovery)
            {
                *slot = true;
            }
        }
        if !declares_recovery.iter().any(|&declares| declares) {
            return Ok(None);
        }
        let max_symbol_index = trees
            .machines
            .iter()
            .filter(|machine| machine.symbol.is_valid())
            .map(|machine| machine.symbol.arena_index() as usize)
            .max();
        let mut machine_by_symbol = vec![None; max_symbol_index.map_or(0, |index| index + 1)];
        for (index, machine) in trees.machines.iter().enumerate() {
            if machine.symbol.is_valid() {
                let slot = &mut machine_by_symbol[machine.symbol.arena_index() as usize];
                if slot.is_none() {
                    *slot = Some(index as u32);
                }
            }
        }
        let lookup = |symbol: symbols::SymbolHandle| -> Option<usize> {
            lookup_selected_machine(trees, &machine_by_symbol, symbol)
        };
        for conformance in &trees.conformances {
            for row in &conformance.rows {
                if [row.realization_machine, row.realization_state]
                    .into_iter()
                    .any(|symbol| {
                        lookup(symbol).is_some_and(|index| {
                            trees.machines[index].has_structural_type_equations
                        })
                    })
                {
                    return Err(vec![
                        Diagnostic::error(
                            "conformance realization retains an undisclosed machine structural equation",
                        )
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::UnsolvedStructuralEquationSelection,
                        ),
                    ]);
                }
            }
        }
        // A call also stores its function name as a child expression. Check that
        // occurrence with its call; a function selected on its own still needs
        // the refusal in `expression`. Match both the handle and selected declaration.
        let mut call_callees = Vec::new();
        let mut retain_callee = |callee: ExpressionHandle,
                                 target: symbols::SymbolHandle,
                                 name: &str| {
            if !callee.is_valid() || !target.is_valid() {
                return;
            }
            let ExpressionNode::Name(path) = trees.tables.bodies.expressions.expression(callee)
            else {
                return;
            };
            if !path.symbol.is_valid() {
                return;
            }
            // A name selects the machine; a call selects its exact entry state.
            // Reuse call resolution's entry rule rather than accepting any child.
            let selected = path.symbol;
            if selected == target
                || (trees.symbols.get(selected).kind == symbols::SymbolKind::Machine
                    && crate::names::machine_entry_symbol(&trees.symbols, selected, name) == target)
            {
                call_callees.push(callee);
            }
        };
        for (_, resolved) in &sources.expressions {
            if let ExpressionNode::Call(call) =
                trees.tables.bodies.expressions.expression(*resolved)
            {
                retain_callee(call.callee, call.target_symbol, call.target.as_str());
            }
        }
        for (_, resolved) in &sources.statements {
            if let Statement::Call(call) = trees.tables.declarations.state_statements.get(*resolved)
            {
                retain_callee(call.callee, call.target_symbol, call.target.as_str());
            }
        }
        if call_callees.len() > 1 && !call_callees.is_sorted_by_key(expression_key) {
            call_callees.sort_unstable_by_key(expression_key);
        }
        call_callees.dedup();
        Ok(Some(Self {
            binders: BinderClosures::build(trees),
            call_callees,
            machine_by_symbol,
            declares_recovery,
        }))
    }

    fn selected_machine(
        &self,
        trees: &SymbolResolvedTrees,
        symbol: symbols::SymbolHandle,
    ) -> Option<usize> {
        lookup_selected_machine(trees, &self.machine_by_symbol, symbol)
    }

    /* The selected machine whose omitted arguments this expression's call recovers. */
    fn expression<'trees>(
        &self,
        trees: &'trees SymbolResolvedTrees,
        resolved: ExpressionHandle,
    ) -> Result<
        Option<(
            usize,
            &'trees crate::source_resolved::expression::TableCallExpression,
        )>,
        Vec<Diagnostic>,
    > {
        match trees.tables.bodies.expressions.expression(resolved) {
            ExpressionNode::Call(call) => Ok(self
                .call(trees, call.target_symbol, &call.machine_arguments)?
                .map(|index| (index, call.as_ref()))),
            ExpressionNode::Name(path)
                if self
                    .call_callees
                    .binary_search_by_key(&expression_key(&resolved), expression_key)
                    .is_err()
                    && self
                        .selected_machine(trees, path.symbol)
                        .is_some_and(|index| {
                            trees.machines[index].has_structural_type_equations
                        }) =>
            {
                Err(vec![
                    Diagnostic::error(
                        "machine with structural equations requires a closed explicit call; noncall selection retains an unsolved equation",
                    )
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::UnsolvedStructuralEquationSelection,
                    )
                    .with_source_span(trees.tables.bodies.expressions.source_span(resolved)),
                ])
            }
            _ => Ok(None),
        }
    }

    /* The selected machine whose omitted arguments this call statement recovers. */
    fn statement<'trees>(
        &self,
        trees: &'trees SymbolResolvedTrees,
        resolved: Handle<Statement>,
    ) -> Result<Option<(usize, &'trees crate::source_resolved::statement::Call)>, Vec<Diagnostic>>
    {
        let Statement::Call(call) = trees.tables.declarations.state_statements.get(resolved) else {
            return Ok(None);
        };
        Ok(self
            .call(trees, call.target_symbol, &call.machine_arguments)?
            .map(|index| (index, call)))
    }

    fn call(
        &self,
        trees: &SymbolResolvedTrees,
        target: symbols::SymbolHandle,
        arguments: &[crate::source_resolved::expression::StaticMachineArgument],
    ) -> Result<Option<usize>, Vec<Diagnostic>> {
        let callee = self.selected_machine(trees, target);
        self.reject_machine_arguments(trees, callee, arguments)?;
        let Some(index) = callee else {
            return Ok(None);
        };
        if !self.declares_recovery.get(index).copied().unwrap_or(false) {
            return Ok(None);
        }
        let closure = classify_selected_arguments(&self.binders, trees, arguments);
        let complete_tuple = supplies_complete_tuple(trees, index, arguments);
        if complete_tuple && closure == ArgumentClosure::ConstBinder {
            return Err(open_caller_binder());
        }
        if complete_tuple && closure == ArgumentClosure::TypeBinder {
            return Ok(None);
        }
        if closure != ArgumentClosure::Closed {
            return Err(open_caller_binder());
        }
        Ok(Some(index))
    }

    fn reject_machine_arguments(
        &self,
        trees: &SymbolResolvedTrees,
        callee: Option<usize>,
        arguments: &[crate::source_resolved::expression::StaticMachineArgument],
    ) -> Result<(), Vec<Diagnostic>> {
        let parameters = callee.map(|index| trees.machine_type_parameters(&trees.machines[index]));
        for (position, argument) in arguments.iter().enumerate() {
            let fills_requirement = parameters
                .and_then(|parameters| parameters.get(position))
                .is_some_and(|parameter| {
                    matches!(
                        parameter.kind,
                        crate::source_resolved::data::TypeParameterKind::Machine { .. }
                    )
                });
            if !fills_requirement
                && self
                    .selected_machine(trees, argument.symbol)
                    .is_some_and(|index| trees.machines[index].has_structural_type_equations)
            {
                return Err(vec![
                    Diagnostic::error(
                        "machine structural equation remains unsolved in a noncall static argument",
                    )
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::UnsolvedStructuralEquationSelection,
                    ),
                ]);
            }
            if let Some(application) = &argument.application {
                self.reject_machine_arguments(trees, None, &application.arguments)?;
            }
        }
        Ok(())
    }
}

fn lookup_selected_machine(
    trees: &SymbolResolvedTrees,
    machine_by_symbol: &[Option<u32>],
    symbol: symbols::SymbolHandle,
) -> Option<usize> {
    if !symbol.is_valid() {
        return None;
    }
    let declaration = trees.symbols.get(symbol);
    let owner = match declaration.kind {
        symbols::SymbolKind::Machine => symbol,
        symbols::SymbolKind::State => declaration.parent,
        _ => return None,
    };
    if !owner.is_valid() {
        return None;
    }
    let index = (*machine_by_symbol.get(owner.arena_index() as usize)?)? as usize;
    (trees.machines[index].symbol == owner).then_some(index)
}

fn expression_key(handle: &ExpressionHandle) -> (u32, u32) {
    (handle.generation(), handle.arena_index())
}

/*
    Whether `complete` would rewrite or refuse anything on this pass's output.
    A program `complete` would refuse counts as needing it, so the provisional
    route reports that refusal exactly as before.
*/
fn completion_needed(
    syntax: &SyntaxTrees,
    trees: &SymbolResolvedTrees,
    sources: &SourceLinks,
) -> bool {
    let scan = match CompletionScan::new(syntax, trees, sources) {
        Ok(Some(scan)) => scan,
        Ok(None) => return false,
        Err(_) => return true,
    };
    sources
        .expressions
        .iter()
        .any(|(_, resolved)| !matches!(scan.expression(trees, *resolved), Ok(None)))
        || sources
            .statements
            .iter()
            .any(|(_, resolved)| !matches!(scan.statement(trees, *resolved), Ok(None)))
}

pub(crate) fn complete(
    syntax: &mut SyntaxTrees,
    trees: &SymbolResolvedTrees,
    sources: &SourceLinks,
    selection: &ConstantSelection<'_>,
) -> Result<(), Vec<Diagnostic>> {
    let selection = selection.with_array_lengths(argument_types::array_lengths(trees, sources));
    let selection = &selection;
    let Some(scan) = CompletionScan::new(syntax, trees, sources)? else {
        return Ok(());
    };
    let mut completed_type_roots = Vec::new();
    for (original, resolved) in &sources.expressions {
        let Some((index, call)) = scan.expression(trees, *resolved)? else {
            continue;
        };
        let syntax_trees::expression::ExpressionNode::Call(authored) =
            syntax.expressions.expression(*original).clone()
        else {
            return Err(vec![
                Diagnostic::error("machine equation application lost its authored call")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]);
        };
        let ordinary_types =
            call_constraints(syntax, trees, sources, call, Some(*resolved), selection);
        let roots = complete_authored_call(
            syntax,
            index,
            *original,
            authored,
            ordinary_types,
            sources,
            selection,
        )?;
        completed_type_roots.extend(roots);
    }
    for (original, resolved) in &sources.statements {
        let Some((index, call)) = scan.statement(trees, *resolved)? else {
            continue;
        };
        let StatementNode::Call(statement) = syntax.statements.statement(*original).clone() else {
            return Err(vec![
                Diagnostic::error("machine equation application lost its authored statement")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]);
        };
        let authored = statement.call(syntax).clone();
        let ordinary_types =
            argument_types::statement_constraints(syntax, trees, sources, call, selection);
        let roots = complete_authored_call(
            syntax,
            index,
            statement.expression,
            Box::new(authored),
            ordinary_types,
            sources,
            selection,
        )?;
        completed_type_roots.extend(roots);
    }
    if completed_type_roots.is_empty() {
        return Ok(());
    }
    let mut positions = Vec::new();
    for &root in &completed_type_roots {
        super::generic_data::collect_type_positions(syntax, root, &mut positions, false);
    }
    if positions.is_empty() {
        return Ok(());
    }
    // A completed argument follows the authored rule: only an application of
    // a template with type equations becomes an instance. Materializing
    // `Token<SEVEN>` here while the caller's own `Token<SEVEN>` stays an
    // application would give one type two record identities.
    super::generic_data::materialize_equation_applications(syntax, selection, positions.clone())?;
    if !super::generic_data::equation_applications(syntax, selection, positions).is_empty() {
        return Err(vec![
            Diagnostic::error(
                "machine equation type argument retains an unnormalized data application",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
        ]);
    }
    Ok(())
}

/*
    Every type equation among a machine's `requires` facts, closed definitions
    included; completion solves omitted arguments from all of them.
*/
fn requirement_equations(
    syntax: &SyntaxTrees,
    machine: &Machine,
) -> Vec<type_equations::TypeEquation> {
    if machine.type_parameters.is_empty() {
        return Vec::new();
    }
    let requirements = syntax.items.requirement_facts(machine.contracts);
    if requirements.is_empty() {
        return Vec::new();
    }
    type_equations::classify_type_equations(
        syntax,
        syntax.items.type_parameters(machine.type_parameters),
        &requirements,
    )
}

fn supplies_complete_tuple(
    trees: &SymbolResolvedTrees,
    index: usize,
    arguments: &[crate::source_resolved::expression::StaticMachineArgument],
) -> bool {
    let machine = &trees.machines[index];
    arguments.len() == machine.type_parameters.count() as usize + machine.conformance_bounds.len()
}

fn open_caller_binder() -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(
            "machine equation retains an open caller binder; supply a closed explicit static argument",
        )
        .with_refusal_kind(
            diagnostics::ResolutionRefusalKind::UnsolvedStructuralEquationSelection,
        ),
    ]
}

/*
    How open a selected static tuple is. A type binder can still be discharged
    by a later predicate or guard. A const or value binder cannot: matching
    would treat its spelling as a closed declaration of the same name.
*/
#[derive(Clone, Copy, PartialEq, Eq)]
enum ArgumentClosure {
    Closed,
    TypeBinder,
    ConstBinder,
}

impl ArgumentClosure {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::ConstBinder, _) | (_, Self::ConstBinder) => Self::ConstBinder,
            (Self::TypeBinder, _) | (_, Self::TypeBinder) => Self::TypeBinder,
            (Self::Closed, Self::Closed) => Self::Closed,
        }
    }
}

/*
    Type-parameter closure keyed by symbol arena index. Built once per
    completion so each selected argument does not rescan the parameter arena.
*/
struct BinderClosures {
    by_symbol: Vec<Option<ArgumentClosure>>,
}

impl BinderClosures {
    fn build(trees: &SymbolResolvedTrees) -> Self {
        let mut by_symbol = vec![None; trees.symbols.symbols().len()];
        for (_, parameter) in trees.tables.declarations.data_type_parameters.iter() {
            let index = parameter.symbol.arena_index() as usize;
            if index >= by_symbol.len() {
                continue;
            }
            by_symbol[index] = Some(match &parameter.kind {
                crate::source_resolved::data::TypeParameterKind::Type
                | crate::source_resolved::data::TypeParameterKind::Implementation => {
                    ArgumentClosure::TypeBinder
                }
                _ => ArgumentClosure::ConstBinder,
            });
        }
        Self { by_symbol }
    }

    fn get(&self, symbol: symbols::SymbolHandle) -> Option<ArgumentClosure> {
        self.by_symbol
            .get(symbol.arena_index() as usize)
            .copied()
            .flatten()
    }
}

fn classify_selected_arguments(
    binders: &BinderClosures,
    trees: &SymbolResolvedTrees,
    arguments: &[crate::source_resolved::expression::StaticMachineArgument],
) -> ArgumentClosure {
    let mut closure = ArgumentClosure::Closed;
    for argument in arguments {
        closure = closure.join(binder_closure(binders, trees, argument.symbol));
        if closure == ArgumentClosure::ConstBinder {
            return closure;
        }
        if let Some(application) = &argument.application {
            closure = closure.join(classify_selected_arguments(
                binders,
                trees,
                &application.arguments,
            ));
            if closure == ArgumentClosure::ConstBinder {
                return closure;
            }
        }
        if argument.type_reference.is_valid() {
            closure = closure.join(classify_type_reference(
                binders,
                trees,
                trees.child_type_reference(argument.type_reference),
                0,
            ));
            if closure == ArgumentClosure::ConstBinder {
                return closure;
            }
        }
    }
    closure
}

fn classify_type_reference(
    binders: &BinderClosures,
    trees: &SymbolResolvedTrees,
    reference: &crate::source_resolved::types::TypeReference,
    depth: usize,
) -> ArgumentClosure {
    classify_scoped_type_reference(binders, trees, reference, &[], false, depth)
}

fn classify_callable_contract(
    binders: &BinderClosures,
    trees: &SymbolResolvedTrees,
    contract: crate::source_resolved::callable_values::RuntimeCallableContractHandle,
    bound: &[symbols::SymbolHandle],
    depth: usize,
) -> ArgumentClosure {
    let declaration = trees
        .tables
        .declarations
        .runtime_callable_contracts
        .get(contract);
    let inputs = crate::source_resolved::callable_values::ResolvedSignatureInputs::of(
        trees,
        &declaration.signature,
    );
    classify_signature_inputs(binders, trees, &inputs, bound, depth)
}

fn classify_signature_inputs(
    binders: &BinderClosures,
    trees: &SymbolResolvedTrees,
    inputs: &crate::source_resolved::callable_values::ResolvedSignatureInputs<'_>,
    inherited: &[symbols::SymbolHandle],
    depth: usize,
) -> ArgumentClosure {
    if inputs.has_unresolved_inputs() || depth >= 128 {
        return ArgumentClosure::ConstBinder;
    }
    let mut closure = ArgumentClosure::Closed;
    let mut bound = if inputs.types.is_empty() {
        Vec::new()
    } else {
        inherited.to_vec()
    };
    for (scope, reference) in &inputs.types {
        bound.truncate(inherited.len());
        bound.extend(inputs.bound_symbols(*scope));
        closure = closure.join(classify_scoped_type_reference(
            binders,
            trees,
            reference,
            &bound,
            true,
            depth + 1,
        ));
        if closure == ArgumentClosure::ConstBinder {
            return closure;
        }
    }
    for (scope, symbol) in &inputs.symbols {
        if !inputs.is_bound(*scope, *symbol) && !inherited.contains(symbol) {
            closure = closure.join(binder_closure(binders, trees, *symbol));
            if closure == ArgumentClosure::ConstBinder {
                return closure;
            }
        }
    }
    closure
}

fn classify_scoped_type_reference(
    binders: &BinderClosures,
    trees: &SymbolResolvedTrees,
    reference: &crate::source_resolved::types::TypeReference,
    bound: &[symbols::SymbolHandle],
    in_signature: bool,
    depth: usize,
) -> ArgumentClosure {
    use crate::source_resolved::types::{FixedArrayLength, TypeReference};
    if depth >= 128 {
        return ArgumentClosure::ConstBinder;
    }
    let classify_symbol = |symbol| {
        if bound.contains(&symbol) {
            ArgumentClosure::Closed
        } else if in_signature && !symbol.is_valid() {
            ArgumentClosure::ConstBinder
        } else {
            binder_closure(binders, trees, symbol)
        }
    };
    let classify_child = |reference: &TypeReference| {
        classify_scoped_type_reference(binders, trees, reference, bound, in_signature, depth + 1)
    };
    match reference {
        TypeReference::AliasUse { expansion, .. } => classify_child(expansion),
        TypeReference::Named { symbol, .. } => classify_symbol(*symbol),
        TypeReference::Callable { contract, .. } => {
            classify_callable_contract(binders, trees, *contract, bound, depth + 1)
        }
        TypeReference::Reference(reference) => {
            classify_child(trees.child_type_reference(reference.referee))
        }
        TypeReference::Slice(slice) => {
            classify_child(trees.child_type_reference(slice.element_type))
        }
        TypeReference::FixedArray(array) => {
            let extent = match &array.length {
                FixedArrayLength::Literal(_) => ArgumentClosure::Closed,
                FixedArrayLength::ConstParameter { symbol, .. }
                    if symbol.is_valid()
                        && trees.symbols.get(*symbol).kind == symbols::SymbolKind::Const =>
                {
                    ArgumentClosure::Closed
                }
                FixedArrayLength::ConstParameter { symbol, .. } if in_signature => {
                    classify_symbol(*symbol)
                }
                FixedArrayLength::ConstParameter { symbol, .. } => {
                    let extent = binder_closure(binders, trees, *symbol);
                    if extent == ArgumentClosure::Closed {
                        ArgumentClosure::ConstBinder
                    } else {
                        extent
                    }
                }
                FixedArrayLength::Expression(reference) if in_signature => {
                    classify_child(trees.child_type_reference(*reference))
                }
                FixedArrayLength::ConstCall { machine, .. } if in_signature => {
                    classify_symbol(*machine)
                }
                FixedArrayLength::Expression(_) | FixedArrayLength::ConstCall { .. } => {
                    ArgumentClosure::ConstBinder
                }
            };
            extent.join(classify_child(
                trees.child_type_reference(array.element_type),
            ))
        }
        TypeReference::Constrained(constrained) => {
            let mut closure = classify_child(trees.child_type_reference(constrained.base_type));
            if closure == ArgumentClosure::ConstBinder {
                return closure;
            }
            for constraint in trees
                .tables
                .types
                .constraints
                .span_or_empty(constrained.constraints)
            {
                if let TypeConstraint::Domain(domain) = constraint {
                    for reference in trees.child_type_references(domain.arguments) {
                        closure = closure.join(classify_child(reference));
                        if closure == ArgumentClosure::ConstBinder {
                            return closure;
                        }
                    }
                }
            }
            closure
        }
        TypeReference::Generic(generic) => {
            let mut closure = classify_symbol(generic.base_symbol);
            if closure == ArgumentClosure::ConstBinder {
                return closure;
            }
            for reference in trees.child_type_references(generic.arguments) {
                closure = closure.join(classify_child(reference));
                if closure == ArgumentClosure::ConstBinder {
                    return closure;
                }
            }
            closure
        }
        /*
            A const expression is open only when it names a caller binder. A
            closed one, such as the `257` in `u64 in AtMost<257>`, is a fixed
            argument the equation may match.
        */
        TypeReference::ConstExpression(expression) => {
            let inputs =
                crate::source_resolved::callable_values::ResolvedSignatureInputs::of_expression(
                    trees,
                    expression.expression,
                );
            classify_signature_inputs(binders, trees, &inputs, bound, depth + 1)
        }
        TypeReference::Unit => ArgumentClosure::Closed,
    }
}

/*
    A caller binder's closure. Closed names, including a selected `const`
    declaration, are not binders. A type or implementation parameter can be
    refined later; every other binder is a const or value the equation must
    not recover by spelling.
*/
fn binder_closure(
    binders: &BinderClosures,
    trees: &SymbolResolvedTrees,
    symbol: symbols::SymbolHandle,
) -> ArgumentClosure {
    if !symbol.is_valid() {
        return ArgumentClosure::Closed;
    }
    match trees.symbols.get(symbol).kind {
        symbols::SymbolKind::TypeParameter => {
            binders.get(symbol).unwrap_or(ArgumentClosure::ConstBinder)
        }
        symbols::SymbolKind::Parameter
        | symbols::SymbolKind::MachineParameter
        | symbols::SymbolKind::ConformanceParameter => ArgumentClosure::ConstBinder,
        _ => ArgumentClosure::Closed,
    }
}

/*
    Complete one authored call's machine-argument list and record the type
    roots the completion minted.
*/
/*
    Replace one authored call with its completed argument tuple and return the
    type roots the completion introduced, for later generic materialization.
*/
fn complete_authored_call(
    syntax: &mut SyntaxTrees,
    index: usize,
    expression: syntax_trees::expression::ExpressionHandle,
    mut authored: Box<syntax_trees::expression::TableCallExpression>,
    ordinary_types: argument_types::CallTypeObservations,
    sources: &SourceLinks,
    selection: &ConstantSelection<'_>,
) -> Result<Vec<TypeReferenceHandle>, Vec<Diagnostic>> {
    authored.machine_arguments = complete_arguments(
        syntax,
        index,
        &authored.target,
        &authored.machine_arguments,
        None,
        &ordinary_types.types,
        sources,
        selection,
    )
    .map_err(|error| {
        once(error)
            .chain(ordinary_types.pending_diagnostics)
            .collect::<Vec<_>>()
    })?
    .0;
    let roots = authored
        .machine_arguments
        .iter()
        .map(|argument| argument.type_reference)
        .filter(|reference| reference.is_valid())
        .collect();
    syntax.expressions.replace_expression(
        expression,
        syntax_trees::expression::ExpressionNode::Call(authored),
    );
    Ok(roots)
}

/*
    A syntax-stage atom cannot grant resolved nominal carrier authority.
    Restore its retained source operand so ordinary static-argument admission
    checks the exact declaration and carrier. The original occurrence remains
    the lexical selection scope even when a type reaches a different caller.
*/
fn inferred_const_argument(
    syntax: &mut SyntaxTrees,
    reference: TypeReferenceHandle,
    selection: &ConstantSelection<'_>,
) -> Result<StaticMachineArgument, Diagnostic> {
    let reject = || {
        Diagnostic::error("inferred structural constant lost its authored operand custody")
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid)
    };
    let (authored_expression, materialized_expression, selections, origin_reference) = {
        let normalization = syntax_type_references(syntax)
            .const_argument_normalization(reference)
            .ok_or_else(reject)?;
        (
            normalization.authored_expression,
            normalization.materialized_expression,
            normalization.selections,
            normalization.reference,
        )
    };
    if authored_expression.is_valid() {
        let type_reference = if materialized_expression.is_valid() {
            reference
        } else {
            syntax
                .type_references
                .insert(TypeReferenceNode::ConstExpression(authored_expression))
        };
        return Ok(StaticMachineArgument {
            type_reference,
            path: Box::default(),
            application: None,
            const_literal: None,
            evidence_projection: None,
        });
    }
    let mut origins = syntax_type_references(syntax)
        .const_argument_origins(selections)
        .iter()
        .filter(|origin| origin.reference == origin_reference);
    let origin = origins.next().ok_or_else(reject)?;
    if origins.next().is_some() {
        return Err(reject());
    }
    let name = selection.retained_const_name(syntax, origin)?;
    Ok(StaticMachineArgument {
        type_reference: TypeReferenceHandle::invalid(),
        path: vec![name].into_boxed_slice(),
        application: None,
        const_literal: None,
        evidence_projection: None,
    })
}

/*
    Expose an authored scalar const's value to equation matching without
    replacing its source argument. The immutable static-argument checker still
    owns the selected declaration's exact carrier and policy. Constructor slots
    below have different custody: normalization erases their nested arguments,
    so they must validate those arguments before constructing the type.
*/
fn supplied_const_argument_reference(
    syntax: &mut SyntaxTrees,
    argument: &StaticMachineArgument,
    selection: &ConstantSelection<'_>,
) -> Result<TypeReferenceHandle, Diagnostic> {
    let (value, _) = scalar_const_argument(syntax, argument, selection)?;
    if matches!(
        value.decode_encoding(),
        Some(
            DecodedCanonicalConstValue::Array { .. }
                | DecodedCanonicalConstValue::Record { .. }
                | DecodedCanonicalConstValue::Variant { .. }
        )
    ) {
        let first = argument.path.first().ok_or_else(|| {
            Diagnostic::error("structural const argument lost its source selection")
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ConstantCustodyInvalid)
        })?;
        let name = Identifier::new(argument.path.joined_path_in(syntax), first.source_span());
        return Ok(syntax
            .type_references
            .insert(TypeReferenceNode::Named(name)));
    }
    scalar_const_argument_reference(syntax, value)
}

/*
    Select one scalar value while retaining its declaration's type separately.
    A Boolean keyword/atom has known Boolean authority and no declaration type.
    Direct machine arguments keep their original syntax for immutable checking;
    constructor normalization must consume the declared type before erasure.
*/
fn scalar_const_argument(
    syntax: &SyntaxTrees,
    argument: &StaticMachineArgument,
    selection: &ConstantSelection<'_>,
) -> Result<(CanonicalConstValue, TypeReferenceHandle), Diagnostic> {
    let reject = |reason: &str| {
        Diagnostic::error(format!("machine equation application {reason}"))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::StructuralEquationConflict)
    };
    if argument.type_reference.is_valid()
        || argument.application.is_some()
        || argument.evidence_projection.is_some()
        || argument.const_literal.is_some()
    {
        return Err(reject("requires a closed scalar const argument"));
    }
    let Some(first) = argument.path.first() else {
        return Err(reject("requires a selected scalar const argument"));
    };
    let name = Identifier::new(argument.path.joined_path_in(syntax), first.source_span());
    if let Some(value) = type_equations::normalized_boolean_argument(name.as_str(syntax)) {
        return Ok((
            CanonicalConstValue::boolean(value),
            TypeReferenceHandle::default(),
        ));
    }
    let definition = selection.select(syntax, &name)?.ok_or_else(|| {
        reject("requires an unambiguous selected scalar const argument")
            .with_source_span(name.source_span())
    })?;
    let value =
        canonicalize_selected_declared_const_definition(syntax, &definition, Some(selection))
            .map_err(|reason| reject(&reason).with_source_span(name.source_span()))?;
    Ok((value, definition.type_reference))
}

fn scalar_const_argument_reference(
    syntax: &mut SyntaxTrees,
    value: CanonicalConstValue,
) -> Result<TypeReferenceHandle, Diagnostic> {
    let spelling = match value.decode_encoding() {
        Some(DecodedCanonicalConstValue::Integer { value, .. }) => value.to_string(),
        Some(DecodedCanonicalConstValue::Boolean(value)) => {
            CanonicalConstValue::boolean(value).atom()
        }
        _ => {
            return Err(Diagnostic::error(
                "machine equation application requires an integer or Boolean const argument",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::StructuralEquationConflict));
        }
    };
    Ok(syntax
        .type_references
        .insert(TypeReferenceNode::Named(Identifier::generated(spelling))))
}

/*
    The selected type slot determines how a static application is read.
    Reuse the declaration's telescope rather than treating every static path as
    a type, and retain each occurrence's source context for normal selection.
*/
fn application_argument_reference(
    syntax: &mut SyntaxTrees,
    argument: &StaticMachineArgument,
    kind: &TypeParameterKind,
    selection: &ConstantSelection<'_>,
) -> Result<TypeReferenceHandle, Diagnostic> {
    let reject = |reason: &str| {
        Diagnostic::error(format!("machine equation application {reason}"))
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::StructuralEquationConflict)
    };
    if argument.evidence_projection.is_some() {
        return Err(reject("cannot use evidence as a type or integer argument"));
    }
    match kind {
        TypeParameterKind::Const { type_reference } => {
            let Some(carrier) = syntax_type_references(syntax)
                .type_reference(*type_reference)
                .as_named()
            else {
                return Err(reject("requires a builtin integer constructor parameter"));
            };
            let required_carrier =
                super::generic_data::closed_name_identity(syntax, Some(selection), carrier);
            let boolean = required_carrier
                == Some(super::generic_data::ClosedArgumentIdentity::Builtin(
                    symbols::BuiltinTypeAtom::Bool,
                ));
            if argument.const_literal.is_none() {
                let (value, declared_type) = scalar_const_argument(syntax, argument, selection)?;
                if declared_type.is_valid()
                    && closed_argument_identity(syntax, Some(selection), declared_type, false)
                        != required_carrier
                {
                    return Err(reject(
                        "has a constructor argument with a different declared carrier",
                    ));
                }
                match value.decode_encoding() {
                    Some(DecodedCanonicalConstValue::Boolean(_)) if boolean => {}
                    Some(DecodedCanonicalConstValue::Integer { .. })
                        if !boolean && const_binder_envelope(carrier.as_str(syntax)).is_some() => {}
                    Some(
                        DecodedCanonicalConstValue::Array { .. }
                        | DecodedCanonicalConstValue::Record { .. }
                        | DecodedCanonicalConstValue::Variant { .. },
                    ) if declared_type.is_valid() && required_carrier.is_some() => {
                        let first = argument.path.first().ok_or_else(|| {
                            reject("lost its structural constructor argument selection")
                        })?;
                        let name = Identifier::new(
                            argument.path.joined_path_in(syntax),
                            first.source_span(),
                        );
                        return Ok(syntax
                            .type_references
                            .insert(TypeReferenceNode::Named(name)));
                    }
                    _ => {
                        return Err(reject(
                            "has a constructor argument with a different scalar kind",
                        ));
                    }
                }
                return scalar_const_argument_reference(syntax, value);
            }
            if boolean {
                return Err(reject("requires a closed Boolean constructor argument"));
            }
            let literal = argument
                .const_literal
                .as_ref()
                .ok_or_else(|| reject("requires a closed integer constructor argument"))?;
            if literal.landing().is_some_and(|landing| {
                landing.landed_type.name() != carrier.as_str(syntax)
                    || landing.domain != ArithmeticDomain::Exact
            }) {
                return Err(reject(
                    "has a constructor argument with a different integer meaning",
                ));
            }
            let (minimum, maximum) = const_binder_envelope(carrier.as_str(syntax))
                .ok_or_else(|| reject("requires a builtin integer constructor parameter"))?;
            let value = literal
                .value_bignum()
                .ok_or_else(|| reject("requires an exact integer"))?;
            if value < minimum || value > maximum {
                return Err(reject(
                    "has a constructor constant outside its declared carrier",
                ));
            }
            Ok(syntax
                .type_references
                .insert(TypeReferenceNode::Named(Identifier::generated(
                    value.to_string(),
                ))))
        }
        TypeParameterKind::Type => {
            if argument.const_literal.is_some() {
                return Err(reject("mixes type and value kinds"));
            }
            if argument.type_reference.is_valid() {
                return Ok(argument.type_reference);
            }
            let Some(first) = argument.path.first() else {
                return Err(reject("requires a selected type name"));
            };
            let name = Identifier::new(argument.path.joined_path_in(syntax), first.source_span());
            let Some(application) = &argument.application else {
                return Ok(syntax
                    .type_references
                    .insert(TypeReferenceNode::Named(name)));
            };
            if !application.lifetime_arguments.is_empty() {
                return Err(reject("requires lifetime-free constructor arguments"));
            }
            let integer = selection.integer_family(syntax, &name);
            let arguments = if let Some(sign) = integer {
                let [argument] = application.arguments.as_ref() else {
                    return Err(reject("requires a complete constructor argument tuple"));
                };
                let width_parameter = TypeParameterKind::Const {
                    type_reference: super::integer_widths::width_type(syntax),
                };
                let width =
                    application_argument_reference(syntax, argument, &width_parameter, selection)?;
                if super::integer_widths::normalized_carrier(syntax, sign, width).is_none() {
                    return Err(Diagnostic::error(
                        "integer width requires a positive u64 constant",
                    )
                    .with_source_span(name.source_span())
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::InvalidIntegerWidthApplication,
                    ));
                }
                syntax
                    .type_references
                    .insert_type_reference_handles([width])
            } else {
                let definition = selection.data(syntax, &name).map_err(|reason| {
                    Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::StructuralEquationConflict,
                    )
                })?;
                if !definition.lifetime_parameters.is_empty() {
                    return Err(reject("requires lifetime-free constructor arguments"));
                }
                if definition.type_parameters.count() as usize != application.arguments.len() {
                    return Err(reject("requires a complete constructor argument tuple"));
                }
                let parameters = syntax_items(syntax)
                    .type_parameters(definition.type_parameters)
                    .iter()
                    .map(|parameter| parameter.kind.clone())
                    .collect::<Vec<_>>();
                let mut lowered = Vec::with_capacity(parameters.len());
                for (argument, parameter) in application.arguments.iter().zip(parameters) {
                    lowered.push(application_argument_reference(
                        syntax, argument, &parameter, selection,
                    )?);
                }
                syntax
                    .type_references
                    .insert_type_reference_handles(lowered)
            };
            Ok(syntax.type_references.insert(TypeReferenceNode::Generic {
                base_name: name,
                lifetime_arguments: Default::default(),
                arguments,
            }))
        }
        _ => Err(reject(
            "requires type and integer const constructor parameters",
        )),
    }
}
