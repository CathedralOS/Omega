/*
We account for domain casts, `value as =Keep -Remove +Add` (domains.md,
"Domain casts"): `account` reads each run of entries as the one simultaneous
cast the source wrote and leaves every entry with its target and result type.
*/

/*
The parser leaves one entry node per named domain, innermost first. Typing's
part of the cast is what can be read from declarations: which domain each
entry names, that the entries account for every domain the operand's declared
type carries, each exactly once, and that the result is a well-formed set (a
child with its parents, one arithmetic policy). Each entry then carries the
type before it and after it, and each named domain keeps its declaration on the
node. Whether an addition is allowed (predicates, issuance) and what a removal
must retain are judged where the declaration is checked, not here.

A run typing cannot account for yet (its operand's declared type is not one of
the forms `declared_type` reads) is
recorded on the declaration that holds it (`crate::source_state::deferred_refusals`)
and its entries stay without a result type. Bundled libraries are typed with
every program, so such a run must not stop a program that never reaches it.
*/

use crate::declaration_selection::AuthoredDeclarationSelectionKind;
use crate::source_state::TypedTrees;
use crate::source_state::deferred_refusals::DeferredRequest;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableCastExpression};
use crate::source_state::types::{
    DomainConstraint, DomainConstraintSubject, TypeConstraintNode, TypeReferenceHandle,
    TypeReferenceNode,
};
use crate::tables::expression_table;
use crate::types::type_reference::domain_constraints::{
    normalize_domain_constraints_for_type, select_domain_candidates_where,
};
use crate::types::typing_queries::declared_expression_type as declared_type;
use diagnostics::Diagnostic;
use language_core::cast_form::{CastEntry, CastEntryKind};
use numerics::arithmetic::ArithmeticDomain;
use symbols::SymbolHandle;

#[cfg(test)]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Atom {
    Declared(SymbolHandle, semantic_vocabulary::SemanticDomainId),
    Policy(ArithmeticDomain),
}

type Spelled = (Atom, String, Option<TypeConstraintNode>);

struct Named {
    handle: ExpressionHandle,
    entry: CastEntry,
    selection: Option<(
        SymbolHandle,
        semantic_vocabulary::SemanticDomainId,
        arena::HandleSpan<TypeReferenceHandle>,
    )>,
    atoms: Vec<Spelled>,
    label: String,
}

type Run = Vec<(ExpressionHandle, TableCastExpression, CastEntry)>;

/// Why a run is not accounted: a source error, or a form typing does not
/// serve yet.
enum Unaccounted {
    Rejected(Diagnostic),
    Deferred(DeferredRequest),
}

impl From<Diagnostic> for Unaccounted {
    fn from(diagnostic: Diagnostic) -> Self {
        Self::Rejected(diagnostic)
    }
}

fn read_run(program: &TypedTrees, outermost: ExpressionHandle) -> Run {
    let mut run = Vec::new();
    let mut cursor = outermost;
    while let Some(cast) = program.expression_table.cast_node(cursor).copied() {
        let Some(entry) = cast.form.entry() else {
            break;
        };
        run.push((cursor, cast, entry));
        if entry.first {
            break;
        }
        cursor = cast.value;
    }
    run.reverse();
    run
}

/// A membership can immediately observe a signed cast. Compute inner casts
/// first, using the same accounting as the enclosing declaration. During
/// expression lowering the source can still supply an operand declaration
/// whose formal or local has not yet been installed in the typed tables.
pub(crate) fn type_for_domain_selection(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    owner: SymbolHandle,
    mut expression: ExpressionHandle,
    source_type: impl FnOnce(
        &mut TypedTrees,
        ExpressionHandle,
    ) -> Result<Option<TypeReferenceHandle>, Diagnostic>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    let mut runs = Vec::new();
    let mut carrier = loop {
        if let Some(known) = declared_type(program, owner, expression) {
            break Some(known);
        }
        let run = read_run(program, expression);
        let Some((_, first, _)) = run.first() else {
            break source_type(program, expression)?;
        };
        expression = first.value;
        runs.push(run);
    };
    for run in runs.iter().rev() {
        match account_run(
            source,
            program,
            Some(owner),
            run,
            &crate::expressions::construction_destinations::CastDestinations::default(),
            carrier,
        ) {
            Ok(()) => {
                let outer = run.last().expect("a collected cast run is nonempty").0;
                carrier = declared_type(program, owner, outer);
            }
            Err(Unaccounted::Deferred(_)) => return Ok(None),
            Err(Unaccounted::Rejected(diagnostic)) => return Err(diagnostic),
        }
    }
    Ok(carrier)
}

pub(crate) fn domain_cast_operand(
    program: &TypedTrees,
    outermost: ExpressionHandle,
) -> Option<ExpressionHandle> {
    let mut cursor = outermost;
    let mut operand = None;
    while let Some(cast) = program.expression_table.cast_node(cursor) {
        let Some(entry) = cast.form.entry() else {
            break;
        };
        operand = Some(cast.value);
        if entry.first {
            break;
        }
        cursor = cast.value;
    }
    operand
}

/// A domain-only cast names its complete input set with `=` and `-`.
/// Use that set to select an operand call, without establishing any domain
/// or borrowing the post-cast domains from its receiving declaration.
pub(crate) fn call_operand_destination(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    outermost: ExpressionHandle,
    destination: TypeReferenceHandle,
) -> Result<(ExpressionHandle, TypeReferenceHandle), Diagnostic> {
    let run = read_run(program, outermost);
    let Some((_, first, _)) = run.first() else {
        return Err(refuse(
            program,
            outermost,
            "call destination has no domain cast entries".to_owned(),
        ));
    };
    let operand = first.value;
    let slice_element = run[0].2.slice_element;
    let (unconstrained, outer_constraints) = flatten(program, destination);
    let (carrier, view, slice_constraints) = match program
        .type_reference_table
        .type_reference(unconstrained)
    {
        TypeReferenceNode::Reference {
            referee,
            access,
            lifetime,
        } if slice_element => {
            let (referee, access, lifetime) = (*referee, *access, lifetime.clone());
            let (slice_base, slice_constraints) = flatten(program, referee);
            let TypeReferenceNode::Slice { element_type } =
                *program.type_reference_table.type_reference(slice_base)
            else {
                let display = program.display_type_reference_with_constraints(destination);
                return Err(refuse(
                    program,
                    outermost,
                    format!(
                        "bracketed slice element domain cast applies only to a borrowed slice, not `{display}`"
                    ),
                ));
            };
            (
                flatten_base(program, element_type),
                Some((access, lifetime)),
                slice_constraints,
            )
        }
        TypeReferenceNode::Reference {
            referee,
            access,
            lifetime,
        } => {
            let (referee, access, lifetime) = (*referee, *access, lifetime.clone());
            (
                flatten_base(program, referee),
                Some((access, lifetime)),
                Vec::new(),
            )
        }
        _ if slice_element => {
            let display = program.display_type_reference_with_constraints(destination);
            return Err(refuse(
                program,
                outermost,
                format!(
                    "bracketed slice element domain cast applies only to a borrowed slice, not `{display}`"
                ),
            ));
        }
        _ => (unconstrained, None, Vec::new()),
    };
    let named = named_domains(source, program, &run, carrier)?;
    let input: Vec<_> = named
        .into_iter()
        .filter(|entry| {
            matches!(
                entry.entry.kind,
                CastEntryKind::Keep | CastEntryKind::Remove
            )
        })
        .flat_map(|entry| entry.atoms)
        .collect();
    let before = spell(source, program, carrier, &input)?;
    let before = if let Some((access, lifetime)) = view {
        let referee = if slice_element {
            let slice = program
                .type_reference_table
                .insert(TypeReferenceNode::Slice {
                    element_type: before,
                });
            rewrap_constraints(source, program, slice, &slice_constraints)?
        } else {
            before
        };
        let reference = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            });
        rewrap_constraints(source, program, reference, &outer_constraints)?
    } else {
        before
    };
    Ok((operand, before))
}

pub(crate) struct PreparedCasts {
    runs: Vec<Run>,
    initializer_owners: Vec<(SymbolHandle, SymbolHandle)>,
}

impl PreparedCasts {
    pub(crate) fn from_sites(
        program: &TypedTrees,
        sites: Vec<(ExpressionHandle, TableCastExpression)>,
    ) -> Result<Self, Diagnostic> {
        if sites.is_empty() {
            return Ok(Self {
                runs: Vec::new(),
                initializer_owners: Vec::new(),
            });
        }
        // A non-first entry's operand is the previous entry of the same run.
        let expr_key = |handle: ExpressionHandle| (handle.arena_index(), handle.generation());
        let mut inner: Vec<ExpressionHandle> = sites
            .iter()
            .filter(|(_, cast)| !cast.form.entry().is_some_and(|entry| entry.first))
            .map(|(_, cast)| cast.value)
            .collect();
        if inner.len() > 1 && !inner.is_sorted_by_key(|handle| expr_key(*handle)) {
            inner.sort_unstable_by_key(|handle| expr_key(*handle));
        }
        // A retained constant and its exact initializer entry share source
        // expressions. They are one source owner, unlike two unrelated callables
        // that happen to retain the same expression handle.
        let symbol_key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
        let mut initializer_owners = program
            .const_declarations()
            .iter()
            .filter(|declaration| {
                program
                    .tables
                    .machines
                    .is_valid(declaration.evaluation_entry)
            })
            .map(|declaration| {
                (
                    program
                        .tables
                        .machines
                        .get(declaration.evaluation_entry)
                        .symbol,
                    declaration.symbol,
                )
            })
            .collect::<Vec<_>>();
        if initializer_owners.len() > 1
            && !initializer_owners.is_sorted_by_key(|(entry, _)| symbol_key(*entry))
        {
            initializer_owners.sort_unstable_by_key(|(entry, _)| symbol_key(*entry));
        }
        if initializer_owners
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0)
        {
            return Err(Diagnostic::error(
                "domain cast initializer entry has more than one constant owner",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect));
        }
        let mut runs: Vec<Run> = Vec::new();
        for (outermost, _) in sites.iter().filter(|(handle, _)| {
            inner
                .binary_search_by_key(&expr_key(*handle), |h| expr_key(*h))
                .is_err()
        }) {
            runs.push(read_run(program, *outermost));
        }

        Ok(Self {
            runs,
            initializer_owners,
        })
    }

    pub(crate) fn sites(&self) -> impl Iterator<Item = (ExpressionHandle, usize)> + '_ {
        self.runs
            .iter()
            .enumerate()
            .map(|(position, run)| (run[0].0, position))
    }

    pub(crate) fn run_handles(
        &self,
        position: usize,
    ) -> impl Iterator<Item = ExpressionHandle> + '_ {
        self.runs[position].iter().map(|(handle, _, _)| *handle)
    }

    pub(crate) fn account(
        &self,
        position: usize,
        source: &crate::source_resolved::SymbolResolvedTrees,
        program: &mut TypedTrees,
        owners: &crate::expressions::operand_owners::CohortOperandOwners,
        cast_destinations: &crate::expressions::call_and_product_selections::construction_destinations::CastDestinations,
    ) -> Result<(), Diagnostic> {
        let run = &self.runs[position];
        let symbol_key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
        let outermost = run[run.len() - 1].0;
        let mut owner: Option<SymbolHandle> = None;
        for raw_owner in owners
            .expression_owners(outermost)
            .filter(|owner| owner.is_valid())
        {
            let mapped = if self.initializer_owners.is_empty() {
                raw_owner
            } else {
                self.initializer_owners
                    .binary_search_by_key(&symbol_key(raw_owner), |(entry, _)| symbol_key(*entry))
                    .map_or(raw_owner, |position| self.initializer_owners[position].1)
            };
            match owner {
                None => owner = Some(mapped),
                Some(existing) if existing == mapped => {}
                Some(_) => {
                    return Err(Diagnostic::error(
                        "domain cast has more than one exact lexical owner",
                    )
                    .with_source_span(expression_table(program).source_span(outermost))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect));
                }
            }
        }
        let request = match account_run(source, program, owner, run, cast_destinations, None) {
            Ok(()) => return Ok(()),
            Err(Unaccounted::Rejected(diagnostic)) => return Err(diagnostic),
            Err(Unaccounted::Deferred(request)) => request,
        };
        let source_span = program.expression_table.source_span(run[0].0);
        let Some(holder) = owner else {
            return Err(Diagnostic::error(format!(
                "no product route yet: an expression outside every declaration is one {}",
                request.construct()
            ))
            .with_source_span(source_span)
            .with_refusal_kind(diagnostics::TypingRefusalKind::NoProductRoute));
        };
        program.record_deferred_refusal(holder, request, source_span);

        Ok(())
    }
}
fn refuse(program: &TypedTrees, handle: ExpressionHandle, message: String) -> Diagnostic {
    Diagnostic::error(message)
        .with_source_span(expression_table(program).source_span(handle))
        .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid)
}

fn flatten_base(program: &TypedTrees, mut reference: TypeReferenceHandle) -> TypeReferenceHandle {
    while let TypeReferenceNode::Constrained { base_type, .. } =
        program.type_reference_table.type_reference(reference)
    {
        reference = *base_type;
    }
    reference
}

fn flatten(
    program: &TypedTrees,
    mut reference: TypeReferenceHandle,
) -> (TypeReferenceHandle, Vec<TypeConstraintNode>) {
    let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = program.type_reference_table.type_reference(reference)
    else {
        return (reference, Vec::new());
    };
    let first_constraints = *constraints;
    reference = *base_type;
    if !matches!(
        program.type_reference_table.type_reference(reference),
        TypeReferenceNode::Constrained { .. }
    ) {
        return (
            reference,
            program
                .type_reference_table
                .constraints(first_constraints)
                .to_vec(),
        );
    }
    let mut layers = vec![first_constraints];
    while let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = program.type_reference_table.type_reference(reference)
    {
        layers.push(*constraints);
        reference = *base_type;
    }
    let mut flat = Vec::new();
    for layer in layers.into_iter().rev() {
        flat.extend_from_slice(program.type_reference_table.constraints(layer));
    }
    (reference, flat)
}

/// Follow the declaration's own parent membership at the child's exact application.
/// Before preparation only its index expressions need substitution here.
fn ancestors(
    program: &mut TypedTrees,
    carrier: TypeReferenceHandle,
    mut child: Atom,
) -> Result<Vec<Spelled>, Unaccounted> {
    use crate::source_state::domain::refinement_parent;
    let unavailable = || Unaccounted::Deferred(DeferredRequest::DomainCastUnnamedConstraint);
    let mut ancestors = Vec::new();
    while let Atom::Declared(symbol, identity) = child {
        let prepared = program.domain_definition_for_instance(symbol, identity);
        let Some(declaration) = prepared.or_else(|| program.domain_definition(symbol)) else {
            return Err(unavailable());
        };
        let Some(fact) = refinement_parent(program, declaration) else {
            break;
        };
        let parent = fact.domain_symbol;
        let mut parent_id = fact.semantic_domain;
        let mut arguments = if fact.domain_arguments.is_empty() {
            Vec::new()
        } else {
            program
                .type_reference_table
                .type_reference_handles(fact.domain_arguments)
                .to_vec()
        };
        if prepared.is_none() {
            let bindings = program
                .domain_arguments_for_instance(symbol, identity)
                .ok_or_else(unavailable)?;
            if arguments.is_empty() {
                if program.domain_type_parameters(declaration).len() != bindings.len() {
                    return Err(unavailable());
                }
            } else {
                let bindings = bindings.to_vec();
                if !crate::types::type_reference::carrier_qualifications::substitute_indices(
                    program,
                    symbol,
                    &bindings,
                    &mut arguments,
                ) {
                    return Err(unavailable());
                }
            }
            parent_id = program.retain_domain_application(parent, carrier, &arguments)?;
        }
        let definition = program.domain_definition(parent).ok_or_else(unavailable)?;
        child = Atom::Declared(parent, parent_id);
        ancestors.push((
            child,
            domain_label(program, definition),
            Some(TypeConstraintNode::Domain(DomainConstraint {
                name: definition.name.clone(),
                symbol: parent,
                semantic_id: parent_id,
                arguments,
                ..DomainConstraint::default()
            })),
        ));
    }
    Ok(ancestors)
}

/* A domain as a cast entry spells it: its path under the carrier it is declared on. */
fn domain_label(
    program: &TypedTrees,
    definition: &crate::source_state::domain::DomainDefinition,
) -> String {
    let name = definition.name.as_str();
    if !name.contains("::") {
        return name.to_owned();
    }
    name.strip_prefix(
        program
            .display_type_reference(definition.target_type)
            .as_str(),
    )
    .and_then(|rest| rest.strip_prefix("::"))
    .unwrap_or(name)
    .to_owned()
}

fn declared_node(program: &TypedTrees, atom: Atom) -> Option<TypeConstraintNode> {
    let Atom::Declared(symbol, semantic_id) = atom else {
        return None;
    };
    let definition = program.domain_definition(symbol)?;
    Some(TypeConstraintNode::Domain(DomainConstraint {
        name: definition.name.clone(),
        symbol,
        semantic_id,
        ..DomainConstraint::default()
    }))
}

fn is_anonymous_literal(program: &TypedTrees, expression: ExpressionHandle) -> bool {
    crate::source_state::closed_numeric::has_anonymous_numeric_results(program, expression)
}

fn authored_span(
    program: &TypedTrees,
    handle: ExpressionHandle,
) -> Option<source_text::SourceSpan> {
    expression_table(program)
        .authored_selection_occurrences(handle)
        .filter_map(|occurrence| program.authored_declaration_selections().get(occurrence))
        .find(|selection| selection.kind() == AuthoredDeclarationSelectionKind::DomainMembership)
        .map(|selection| selection.source_span())
}

/*
    `value as T +D`: the carrier cast in front of the entries takes an
    operand with no domains (domains.md, "Carrier casts"). Without this
    check the conversion would drop whatever `value` carried without any
    entry naming it, which is the silent removal entries exist to end.
*/
fn refuse_qualified_carrier_operand(
    program: &TypedTrees,
    owner: Option<SymbolHandle>,
    run: &Run,
) -> Result<(), Unaccounted> {
    let (first, first_cast, entry) = run[0];
    if !entry.after_carrier {
        return Ok(());
    }
    let Some(carrier_cast) = program.expression_table.cast_node(first_cast.value) else {
        return Ok(());
    };
    let converted = owner.and_then(|owner| declared_type(program, owner, carrier_cast.value));
    let Some(converted) = converted else {
        if is_anonymous_literal(program, carrier_cast.value) {
            return Ok(());
        }
        return Err(Unaccounted::Deferred(
            DeferredRequest::DomainCastOperandType,
        ));
    };
    if !matches!(
        program.type_reference_table.type_reference(converted),
        TypeReferenceNode::Constrained { .. }
    ) {
        return Ok(());
    }
    let (_, constraints) = flatten(program, converted);
    if !constraints.iter().any(|constraint| {
        !matches!(
            constraint,
            TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Exact)
        )
    }) {
        return Ok(());
    }
    let carried = constraints
        .iter()
        .filter_map(|constraint| match constraint {
            TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Exact) => None,
            TypeConstraintNode::ArithmeticDomain(policy) => Some(policy.name().to_owned()),
            TypeConstraintNode::Domain(domain) => {
                Some(program.domain_definition(domain.symbol).map_or_else(
                    || domain.name.as_str().to_owned(),
                    |definition| domain_label(program, definition),
                ))
            }
            TypeConstraintNode::Named(name) => Some(name.as_str().to_owned()),
        })
        .collect::<Vec<_>>();
    let target = program.display_type_reference(carrier_cast.target_type);
    let removal = carried
        .iter()
        .map(|label| format!("-{label}"))
        .collect::<Vec<_>>()
        .join(" ");
    Err(refuse(
        program,
        first,
        format!(
            "carrier cast `as {target}` converts a value whose type `{}` carries domain `{}`; a carrier cast takes an operand with no domains, so remove them by name first: `value as {removal} as {target} {}`",
            program.display_type_reference_with_constraints(converted),
            carried.join("`, `"),
            entry_label(program, &first_cast),
        ),
    )
    .into())
}

fn entry_label(program: &TypedTrees, cast: &TableCastExpression) -> String {
    expression_table(program)
        .name_path_string(cast.target_label)
        .trim()
        .to_owned()
}

/* An anonymous operand takes its receiving carrier, or a carrier fixed
by a named domain when no receiving type is available. */
fn operand_type(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    owner: Option<SymbolHandle>,
    run: &Run,
    cast_destinations: &crate::expressions::call_and_product_selections::construction_destinations::CastDestinations,
) -> Result<TypeReferenceHandle, Unaccounted> {
    let (first, first_cast, _) = run[0];
    let operand = first_cast.value;
    let destination = cast_destinations.get(run[run.len() - 1].0);
    // A quoted or array literal received by a fixed array is that array's
    // plain carrier: `"000" as +Utf8` into `[u8; 3] in Utf8` is the 3-byte
    // array the literal spells, which the entries then give the domain
    // (domains.md: "`[u8; N] in D` is the same exact `N`-byte fixed-array
    // carrier as `[u8; N]`"). The literal is typed against that carrier as
    // any literal stored into a `[u8; 3]` is.
    if matches!(
        program.expression_table.expression(operand),
        ExpressionNode::String(_) | ExpressionNode::ArrayLiteral(_)
    ) && let Some(destination) = destination
    {
        let plain = flatten_base(program, destination);
        if matches!(
            program.type_reference_table.type_reference(plain),
            TypeReferenceNode::FixedArray { .. }
        ) {
            return Ok(plain);
        }
    }
    if let Some(reference) = owner.and_then(|owner| declared_type(program, owner, operand)) {
        return Ok(reference);
    }
    // A borrow of a declared place or value carries that target's type under
    // the borrow's access mode even when no surrounding destination pre-typed
    // the borrow expression itself (domains.md, "Mutable views").
    // A borrowed range over an array or slice (`@arr[0..2]`, `@mutable arr[0..2]`,
    // or bare `arr[0..2]`) forms a borrowed slice of its element type.
    if let ExpressionNode::Borrow(borrow) = *program.expression_table.expression(operand) {
        if let Some(referee) = owner.and_then(|owner| declared_type(program, owner, borrow.target))
        {
            return Ok(program
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee,
                    access: borrow.access,
                    lifetime: None,
                }));
        }
        if let Some(slice) = borrowed_range_slice_type(program, owner, borrow.target, borrow.access)
        {
            return Ok(slice);
        }
    }
    if let Some(slice) = borrowed_range_slice_type(
        program,
        owner,
        operand,
        language_core::ReferenceAccess::Shared,
    ) {
        return Ok(slice);
    }
    // A quoted literal is a shared view of its bytes in no domain
    // (domains.md, "Byte containers and encoding domains": "Quoted literals
    // supply raw bytes"). With a receiving view it is that view with the
    // domains its referent displays left off, which the entries then add.
    // It keeps no lifetime the destination names: that binder belongs to
    // the destination's declaration (a record's field), and a literal takes
    // the lifetime its use requires (lifetimes.md, "Caller-chosen result
    // lifetimes"), which the reader decides from that use.
    if matches!(
        program.expression_table.expression(operand),
        ExpressionNode::String(_)
    ) {
        let Some(referee) = destination.and_then(|destination| {
            match program.type_reference_table.type_reference(destination) {
                TypeReferenceNode::Reference {
                    referee,
                    access: language_core::ReferenceAccess::Shared,
                    ..
                } => Some(*referee),
                _ => None,
            }
        }) else {
            return Err(Unaccounted::Deferred(
                DeferredRequest::DomainCastOperandType,
            ));
        };
        let referee = flatten_base(program, referee);
        return Ok(program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            }));
    }
    if !is_anonymous_literal(program, operand) {
        return Err(Unaccounted::Deferred(
            DeferredRequest::DomainCastOperandType,
        ));
    }
    if let Some(destination) = destination {
        // The anonymous operand starts unqualified. Taking the full
        // expected type here would silently insert its domains before
        // the authored entries have accounted for them.
        return Ok(flatten_base(program, destination));
    }
    for (handle, cast, _) in run {
        if cast.semantic_domain.is_empty() {
            continue;
        }
        let name = expression_table(program).name_path_string(cast.semantic_domain);
        let candidates = select_domain_candidates_where(
            source,
            program,
            &name,
            authored_span(program, *handle),
            SymbolHandle::invalid(),
            |domain| !crate::source_state::domain::has_carrier_parameter(program, domain),
        );
        if let [domain] = candidates.as_slice() {
            return Ok(domain.target_type);
        }
    }
    let label = entry_label(program, &first_cast);
    Err(refuse(
        program,
        first,
        format!(
            "the literal in `as {label}` has no carrier that the named domain fixes; write the carrier first, as in `5 as i32 +Km`",
        ),
    )
    .into())
}

fn borrowed_range_slice_type(
    program: &mut TypedTrees,
    owner: Option<SymbolHandle>,
    target: ExpressionHandle,
    access: language_core::ReferenceAccess,
) -> Option<TypeReferenceHandle> {
    let ExpressionNode::Indexed(indexed) = *program.expression_table.expression(target) else {
        return None;
    };
    if !matches!(
        program.expression_table.expression(indexed.index),
        ExpressionNode::Range(_)
    ) {
        return None;
    }
    let collection = declared_type(program, owner?, indexed.collection)?;
    let base = flatten_base(program, collection);
    let inner = match program.type_reference_table.type_reference(base) {
        TypeReferenceNode::Reference { referee, .. } => flatten_base(program, *referee),
        _ => base,
    };
    let element_type = match *program.type_reference_table.type_reference(inner) {
        TypeReferenceNode::FixedArray { element_type, .. }
        | TypeReferenceNode::Slice { element_type } => element_type,
        _ => return None,
    };
    let slice = program
        .type_reference_table
        .insert(TypeReferenceNode::Slice { element_type });
    Some(
        program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: slice,
                access,
                lifetime: None,
            }),
    )
}

/* What the operand's type carries: its own constraints and each one's ancestors. */
fn carried(
    program: &mut TypedTrees,
    carrier: TypeReferenceHandle,
    constraints: &[TypeConstraintNode],
) -> Result<Vec<Spelled>, Unaccounted> {
    let mut members: Vec<Spelled> = Vec::with_capacity(constraints.len());
    for constraint in constraints {
        let (atom, label) = match constraint {
            TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Exact) => continue,
            TypeConstraintNode::ArithmeticDomain(policy) => {
                (Atom::Policy(*policy), policy.name().to_owned())
            }
            TypeConstraintNode::Domain(domain)
                if domain.subject == DomainConstraintSubject::Declared
                    && domain.symbol.is_valid() =>
            {
                let semantic_id = if domain.arguments.is_empty() {
                    domain.semantic_id
                } else {
                    let indices = crate::types::type_reference::canonical_domain_indices(
                        program,
                        domain.symbol,
                        carrier,
                        domain.arguments.as_slice().into(),
                    )?;
                    program.retain_domain_application(domain.symbol, carrier, &indices)?
                };
                (
                    Atom::Declared(domain.symbol, semantic_id),
                    program.domain_definition(domain.symbol).map_or_else(
                        || domain.name.as_str().to_owned(),
                        |definition| domain_label(program, definition),
                    ),
                )
            }
            TypeConstraintNode::Domain(_) | TypeConstraintNode::Named(_) => {
                return Err(Unaccounted::Deferred(
                    DeferredRequest::DomainCastUnnamedConstraint,
                ));
            }
        };
        let written = (atom, label, Some(constraint.clone()));
        if let Some(existing) = members.iter_mut().find(|entry| entry.0 == atom) {
            *existing = written;
        } else {
            members.push(written);
        }
        for parent in ancestors(program, carrier, atom)? {
            if !members.iter().any(|entry| entry.0 == parent.0) {
                members.push(parent);
            }
        }
    }
    Ok(members)
}

/* Which domains the entries name, each at most once. */
fn named_domains(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    run: &Run,
    carrier: TypeReferenceHandle,
) -> Result<Vec<Named>, Diagnostic> {
    let mut named: Vec<Named> = Vec::with_capacity(run.len());
    let mut before = None;
    let mut after = None;
    for (handle, cast, entry) in run {
        let label = entry_label(program, cast);
        let mut selection = None;
        let atoms: Vec<Spelled> = if cast.semantic_domain.is_empty() {
            vec![(
                Atom::Policy(cast.domain),
                cast.domain.name().to_owned(),
                Some(TypeConstraintNode::ArithmeticDomain(cast.domain)),
            )]
        } else {
            let name = expression_table(program).name_path_string(cast.semantic_domain);
            let mut candidates = {
                let arguments = program
                    .type_reference_table
                    .type_reference_handles(cast.semantic_domain_arguments);
                select_domain_candidates_where(
                    source,
                    program,
                    &name,
                    authored_span(program, *handle),
                    SymbolHandle::invalid(),
                    |domain| {
                        crate::source_state::domain::domain_accepts_underlying_carrier(
                            program, domain, carrier, arguments,
                        )
                    },
                )
            };
            let competing = candidates.len() > 1;
            if competing {
                use crate::types::type_reference::carrier_qualifications::{
                    CarrierQualifications, DomainUse,
                };
                let arguments = if cast.semantic_domain_arguments.is_empty() {
                    Vec::new()
                } else {
                    program
                        .type_reference_table
                        .type_reference_handles(cast.semantic_domain_arguments)
                        .to_vec()
                };
                for (excluded, side) in [
                    (CastEntryKind::Add, &mut before),
                    (CastEntryKind::Remove, &mut after),
                ] {
                    if entry.kind == excluded {
                        continue;
                    }
                    let available = side.get_or_insert_with(|| {
                        let mut available = CarrierQualifications::default();
                        for (other, cast, entry) in run {
                            if entry.kind == excluded {
                                continue;
                            }
                            if cast.semantic_domain.is_empty() {
                                available.include_policy(cast.domain);
                                continue;
                            }
                            let name =
                                expression_table(program).name_path_string(cast.semantic_domain);
                            let arguments = if cast.semantic_domain_arguments.is_empty() {
                                Vec::new()
                            } else {
                                program
                                    .type_reference_table
                                    .type_reference_handles(cast.semantic_domain_arguments)
                                    .to_vec()
                            };
                            available.include(
                                source,
                                program,
                                carrier,
                                DomainUse {
                                    name: &name,
                                    arguments: &arguments,
                                    reference: authored_span(program, *other),
                                    retained: SymbolHandle::invalid(),
                                },
                            );
                        }
                        available
                    });
                    available.retain_possible(
                        source,
                        program,
                        carrier,
                        &mut candidates,
                        &arguments,
                    );
                }
            }
            let [domain] = candidates.as_slice() else {
                let owner = program.display_type_reference(carrier);
                let reason = match candidates.as_slice() {
                    [] if competing => format!(
                        "names no eligible domain `{name}` on the qualifications of `{owner}`"
                    ),
                    [] => format!("names no visible domain `{name}` of `{owner}`"),
                    [first, second, ..] => format!(
                        "names more than one visible domain `{name}` of `{owner}`: `{}` and `{}`",
                        source.symbols.display_path(first.symbol, "::"),
                        source.symbols.display_path(second.symbol, "::")
                    ),
                    [_] => unreachable!(),
                };
                return Err(refuse(
                    program,
                    *handle,
                    format!(
                        "cast entry `{label}` {reason}. A `+` or `-` after a cast always begins a domain entry; for arithmetic on the cast result, parenthesise the cast"
                    ),
                ));
            };
            let (semantic_id, supplied) =
                crate::types::type_reference::selected_domain_application(
                    program,
                    domain.symbol,
                    carrier,
                    cast.semantic_domain_arguments,
                )?;
            selection = Some((domain.symbol, semantic_id, supplied));
            if domain.alias.is_some() {
                crate::source_state::domain::expanded_alias_members(program, domain.symbol)
                    .map_err(|reason| {
                        refuse(
                            program,
                            *handle,
                            format!("cannot expand cast entry `{label}` ({reason})"),
                        )
                    })?
                    .into_iter()
                    .map(|(member, identity)| {
                        (
                            Atom::Declared(member.symbol, identity),
                            domain_label(program, member),
                            None,
                        )
                    })
                    .collect()
            } else {
                let arguments = if supplied.is_empty() {
                    Vec::new()
                } else {
                    program
                        .type_reference_table
                        .type_reference_handles(supplied)
                        .to_vec()
                };
                vec![(
                    Atom::Declared(domain.symbol, semantic_id),
                    domain_label(program, domain),
                    Some(TypeConstraintNode::Domain(DomainConstraint {
                        name: domain.name.clone(),
                        symbol: domain.symbol,
                        semantic_id,
                        arguments,
                        ..DomainConstraint::default()
                    })),
                )]
            }
        };
        for (atom, domain_label, _) in &atoms {
            if named
                .iter()
                .any(|earlier| earlier.atoms.iter().any(|(seen, _, _)| seen == atom))
            {
                return Err(refuse(
                    program,
                    *handle,
                    format!(
                        "cast entry `{label}` names domain `{domain_label}` a second time in one cast; each domain appears exactly once, as `=`, `-` or `+`",
                    ),
                ));
            }
        }
        named.push(Named {
            handle: *handle,
            entry: *entry,
            selection,
            atoms,
            label,
        });
    }
    Ok(named)
}

fn account_run(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    owner: Option<SymbolHandle>,
    run: &Run,
    cast_destinations: &crate::expressions::call_and_product_selections::construction_destinations::CastDestinations,
    known_operand: Option<TypeReferenceHandle>,
) -> Result<(), Unaccounted> {
    let outermost = run[run.len() - 1].0;
    refuse_qualified_carrier_operand(program, owner, run)?;
    let operand_type = match known_operand {
        Some(operand) => operand,
        None => operand_type(source, program, owner, run, cast_destinations)?,
    };
    // domains.md, "Mutable views": "A cast applies to a reference by
    // accounting for the domains displayed on its referent, with the same
    // syntax ... The cast preserves the referent, lifetime and access mode".
    // domains.md, "Slice element domain casts": "On a borrowed slice,
    // brackets around the domain entries select the immediate element type."
    // Account for the selected level's domains while retaining the complete
    // loan and any slice-level qualifications.
    let slice_element = run[0].2.slice_element;
    let (unconstrained_outer, outer_constraints) = if slice_element {
        flatten(program, operand_type)
    } else {
        (operand_type, Vec::new())
    };
    let (view, slice_constraints, accounted) = match program
        .type_reference_table
        .type_reference(unconstrained_outer)
    {
        TypeReferenceNode::Reference {
            referee,
            access,
            lifetime,
        } if slice_element => {
            let (referee, access, lifetime) = (*referee, *access, lifetime.clone());
            let (slice_base, slice_constraints) = flatten(program, referee);
            let TypeReferenceNode::Slice { element_type } =
                *program.type_reference_table.type_reference(slice_base)
            else {
                let operand_display = program.display_type_reference_with_constraints(operand_type);
                return Err(refuse(
                    program,
                    outermost,
                    format!(
                        "bracketed slice element domain cast applies only to a borrowed slice, not `{operand_display}`"
                    ),
                )
                .into());
            };
            (
                Some((unconstrained_outer, access, lifetime)),
                slice_constraints,
                element_type,
            )
        }
        TypeReferenceNode::Reference {
            referee,
            access,
            lifetime,
        } => (
            Some((unconstrained_outer, *access, lifetime.clone())),
            Vec::new(),
            *referee,
        ),
        _ if slice_element => {
            let operand_display = program.display_type_reference_with_constraints(operand_type);
            return Err(refuse(
                program,
                outermost,
                format!(
                    "bracketed slice element domain cast applies only to a borrowed slice, not `{operand_display}`"
                ),
            )
            .into());
        }
        _ => (None, Vec::new(), operand_type),
    };
    let (carrier, constraints) = flatten(program, accounted);
    let members = carried(program, carrier, &constraints)?;
    let named = named_domains(source, program, run, carrier)?;

    // Each entry against what the operand carries.
    for entry in &named {
        for (atom, domain_label, _) in &entry.atoms {
            let carried = members.iter().any(|member| member.0 == *atom);
            match entry.entry.kind {
                CastEntryKind::Add if carried => {
                    let operand_display =
                        program.display_type_reference_with_constraints(operand_type);
                    return Err(refuse(
                        program,
                        entry.handle,
                        format!(
                            "cast entry `{}` adds domain `{domain_label}`, but the operand's type `{operand_display}` already carries `{domain_label}`; write `={domain_label}` to keep it",
                            entry.label,
                        ),
                    )
                    .into());
                }
                CastEntryKind::Keep | CastEntryKind::Remove if !carried => {
                    let operand_display =
                        program.display_type_reference_with_constraints(operand_type);
                    return Err(refuse(
                        program,
                        entry.handle,
                        format!(
                            "cast entry `{}` names domain `{domain_label}`, but the operand's type `{operand_display}` does not carry `{domain_label}`; only `+{domain_label}` can name a domain the operand lacks",
                            entry.label,
                        ),
                    )
                    .into());
                }
                _ => {}
            }
        }
    }
    let kind_of = |atom: Atom| {
        named
            .iter()
            .find(|entry| entry.atoms.iter().any(|(named, _, _)| *named == atom))
            .map(|entry| entry.entry.kind)
    };
    let mut has_add = false;
    let mut has_remove = false;
    for entry in &named {
        match entry.entry.kind {
            CastEntryKind::Add => has_add = true,
            CastEntryKind::Remove => has_remove = true,
            CastEntryKind::Keep => {}
        }
        if has_add && has_remove {
            break;
        }
    }
    // Only an addition implicitly accounts for its ancestors. An explicitly
    // named ancestor keeps its written position, in either order.
    let mut inherited: Vec<(ExpressionHandle, Option<Spelled>)> = Vec::new();
    if has_add || has_remove {
        for entry in &named {
            if entry.entry.kind == CastEntryKind::Remove {
                continue;
            }
            for (atom, label, _) in &entry.atoms {
                for parent in ancestors(program, carrier, *atom)? {
                    match kind_of(parent.0) {
                        Some(CastEntryKind::Remove) => {
                            return Err(refuse(
                                program,
                                entry.handle,
                                format!(
                                    "domain cast would leave `{label}` without its parent `{}`",
                                    parent.1,
                                ),
                            )
                            .into());
                        }
                        None if entry.entry.kind == CastEntryKind::Add
                            && !inherited.iter().any(|(_, member)| {
                                member.as_ref().is_some_and(|m| m.0 == parent.0)
                            }) =>
                        {
                            inherited.push((entry.handle, Some(parent)));
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    for (atom, label, _) in &members {
        if kind_of(*atom).is_none()
            && !inherited
                .iter()
                .any(|(_, member)| member.as_ref().is_some_and(|m| m.0 == *atom))
        {
            let operand_display = program.display_type_reference_with_constraints(operand_type);
            return Err(refuse(
                program,
                outermost,
                format!(
                    "domain cast leaves attached domain `{label}` unaccounted for: the operand's type `{operand_display}` carries `{label}`, so the cast names it as `={label}` to keep it or `-{label}` to remove it",
                ),
            ).into());
        }
    }
    let surviving_policies = named
        .iter()
        .filter(|entry| entry.entry.kind != CastEntryKind::Remove)
        .flat_map(|entry| &entry.atoms)
        .filter(|(atom, _, _)| matches!(atom, Atom::Policy(_)))
        .count();
    if surviving_policies > 1 {
        let policies = named
            .iter()
            .filter(|entry| entry.entry.kind != CastEntryKind::Remove)
            .flat_map(|entry| &entry.atoms)
            .filter(|(atom, _, _)| matches!(atom, Atom::Policy(_)))
            .map(|(_, label, _)| format!("`{label}`"))
            .collect::<Vec<_>>();
        return Err(refuse(
            program,
            outermost,
            format!(
                "domain cast would leave competing arithmetic policies {} on one type; remove one of them in the same cast",
                policies.join(" and "),
            ),
        )
        .into());
    }
    // Intermediate entries carry the exact set accounted for so far.
    // Only the whole simultaneous run needs a closed refinement chain.
    let initial_atoms: Vec<Atom> = if has_add {
        members.iter().map(|(atom, _, _)| *atom).collect()
    } else {
        Vec::new()
    };
    let mut running = members;
    let mut first_before = TypeReferenceHandle::invalid();
    let mut last_after = TypeReferenceHandle::invalid();
    let mut removed_domains = Vec::new();
    let mut entry_handles = Vec::with_capacity(named.len());
    let mut adds_trapping_policy = false;
    let mut current_inner = if named.is_empty() {
        TypeReferenceHandle::invalid()
    } else {
        spell(source, program, carrier, &running)?
    };
    for (position, entry) in named.into_iter().enumerate() {
        entry_handles.push(entry.handle);
        let before = current_inner;
        let after = match entry.entry.kind {
            CastEntryKind::Keep => before,
            CastEntryKind::Remove => {
                running.retain(|member| !entry.atoms.iter().any(|removed| removed.0 == member.0));
                let entry_args = entry
                    .selection
                    .map_or(arena::HandleSpan::empty(), |(_, _, args)| args);
                for (atom, _, node) in &entry.atoms {
                    if let Atom::Declared(symbol, semantic_id) = *atom {
                        let arguments = if let Some(TypeConstraintNode::Domain(domain)) = node
                            && !domain.arguments.is_empty()
                        {
                            program
                                .type_reference_table
                                .insert_type_reference_handles(domain.arguments.iter().copied())
                        } else if entry.atoms.len() == 1 {
                            entry_args
                        } else {
                            arena::HandleSpan::empty()
                        };
                        removed_domains.push(
                            crate::source_state::expression::ResolvedDomainEntry {
                                symbol,
                                semantic_id,
                                arguments,
                                entry: entry.handle,
                            },
                        );
                    }
                }
                spell(source, program, carrier, &running)?
            }
            CastEntryKind::Add => {
                if !adds_trapping_policy
                    && entry
                        .atoms
                        .iter()
                        .any(|(atom, _, _)| *atom == Atom::Policy(ArithmeticDomain::Trapping))
                {
                    adds_trapping_policy = true;
                }
                running.extend(entry.atoms);
                for (site, parent) in &mut inherited {
                    if *site == entry.handle
                        && let Some(parent) = parent.take()
                        && !running.iter().any(|member| member.0 == parent.0)
                    {
                        running.push(parent);
                    }
                }
                spell(source, program, carrier, &running)?
            }
        };
        current_inner = after;
        // A view's entry carries the same reference to each referent type.
        let (before, after) = match &view {
            Some((ref_occurrence, access, lifetime)) => {
                let mut lent = |inner| -> Result<TypeReferenceHandle, Diagnostic> {
                    let referee = if slice_element {
                        let slice = program
                            .type_reference_table
                            .insert(TypeReferenceNode::Slice {
                                element_type: inner,
                            });
                        rewrap_constraints(source, program, slice, &slice_constraints)?
                    } else {
                        inner
                    };
                    // Changing the displayed domains does not move a named
                    // lifetime into the caller's declaration.
                    let occurrence = program
                        .type_reference_table
                        .fresh_occurrence(*ref_occurrence);
                    program.type_reference_table.substitute_node(
                        occurrence,
                        TypeReferenceNode::Reference {
                            referee,
                            access: *access,
                            lifetime: lifetime.clone(),
                        },
                    );
                    rewrap_constraints(source, program, occurrence, &outer_constraints)
                };
                let wrapped_before = if position == 0 || entry.entry.kind == CastEntryKind::Add {
                    lent(before)?
                } else {
                    TypeReferenceHandle::invalid()
                };
                (wrapped_before, lent(after)?)
            }
            None => (before, after),
        };
        if position == 0 {
            first_before = before;
        }
        last_after = after;
        let ExpressionNode::Cast(cast) = program.expression_table.expression_mut(entry.handle)
        else {
            continue;
        };
        if let Some((symbol, identity, arguments)) = entry.selection {
            cast.semantic_domain_arguments = arguments;
            cast.semantic_domain_symbol = symbol;
            cast.semantic_domain_id = identity;
        }
        match entry.entry.kind {
            CastEntryKind::Add => {
                cast.target_type = before;
                cast.result_type = after;
            }
            CastEntryKind::Keep | CastEntryKind::Remove => {
                cast.target_type = after;
                cast.result_type = after;
                // Keep the written policy as the entry's identity. The
                // settled result type already records whether it survives;
                // source capture still distinguishes it from a named domain.
            }
        }
    }
    let mut added_domains = Vec::new();
    if has_add {
        for (atom, _, node) in &running {
            if let Atom::Declared(symbol, semantic_id) = *atom
                && !initial_atoms.contains(atom)
                && !added_domains.iter().any(
                    |existing: &crate::source_state::expression::ResolvedDomainEntry| {
                        existing.symbol == symbol && existing.semantic_id == semantic_id
                    },
                )
            {
                let arguments = if let Some(TypeConstraintNode::Domain(domain)) = node
                    && !domain.arguments.is_empty()
                {
                    program
                        .type_reference_table
                        .insert_type_reference_handles(domain.arguments.iter().copied())
                } else {
                    arena::HandleSpan::empty()
                };
                added_domains.push(crate::source_state::expression::ResolvedDomainEntry {
                    symbol,
                    semantic_id,
                    arguments,
                    entry: outermost,
                });
            }
        }
    }
    program.expression_table.set_resolved_domain_cast(
        outermost,
        crate::source_state::expression::ResolvedDomainCast {
            operand: run[0].1.value,
            input_type: first_before,
            result_type: last_after,
            slice_element,
            added_domains,
            removed_domains,
            entry_handles,
            adds_trapping_policy,
        },
    );
    Ok(())
}

fn spell(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    carrier: TypeReferenceHandle,
    members: &[Spelled],
) -> Result<TypeReferenceHandle, Diagnostic> {
    if members.is_empty() {
        return Ok(carrier);
    }
    if let [(Atom::Policy(policy), _, _)] = members
        && let TypeReferenceNode::Named { symbol, .. } =
            program.type_reference_table.type_reference(carrier)
        && let Some(retained) = program
            .type_reference_table
            .find_arithmetic_result_type_reference(*symbol, *policy)
    {
        return Ok(retained);
    }
    let constraints = members
        .iter()
        .filter_map(|(atom, _, node)| node.clone().or_else(|| declared_node(program, *atom)))
        .collect::<Vec<_>>();
    let constraints = program.type_reference_table.insert_constraints(constraints);
    let reference = program
        .type_reference_table
        .insert(TypeReferenceNode::Constrained {
            base_type: carrier,
            constraints,
        });
    normalize_domain_constraints_for_type(source, program, reference)?;
    Ok(reference)
}

fn rewrap_constraints(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    base_type: TypeReferenceHandle,
    constraints: &[TypeConstraintNode],
) -> Result<TypeReferenceHandle, Diagnostic> {
    if constraints.is_empty() {
        return Ok(base_type);
    }
    let span = program
        .type_reference_table
        .insert_constraints(constraints.iter().cloned());
    let constrained = program
        .type_reference_table
        .insert(TypeReferenceNode::Constrained {
            base_type,
            constraints: span,
        });
    normalize_domain_constraints_for_type(source, program, constrained)?;
    Ok(constrained)
}
