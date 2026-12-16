//! A default's ordinary value reads select the declaring trait's binders.
//! Close those reads in the selected map before its body is specialized.

use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::references::{
    DeclarationSelection, collect_selected_program_operand_owners,
};
use crate::source_state::trait_definition::ConformanceRowSource;
use crate::source_state::{SymbolRebinding, TypedTrees};
use symbols::{SymbolHandle, SymbolKind};
use typed_trees::static_operand_binding::{Identity, Operand, Stop};

#[derive(Clone, Copy, PartialEq, Eq)]
struct DefaultMember {
    machine: SymbolHandle,
    declaring: SymbolHandle,
    requirement: SymbolHandle,
}

struct Read {
    member: DefaultMember,
    binder: SymbolHandle,
    expression: ExpressionHandle,
}

#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn prepare(
    program: &mut TypedTrees,
    demanded: Option<&DeclarationSelection>,
) -> Result<(), String> {
    prepare_reporting_changes(program, demanded).map(|_| ())
}

pub(crate) fn prepare_reporting_changes(
    program: &mut TypedTrees,
    demanded: Option<&DeclarationSelection>,
) -> Result<bool, String> {
    let roots = selected_defaults(program, demanded);
    if roots.is_empty() {
        return Ok(false);
    }
    let mut reads = reads(program, roots)?;
    if reads.is_empty() {
        return Ok(false);
    }
    if reads.len() > 1
        && !reads
            .is_sorted_by_key(|read| (read.member.machine.arena_index(), read.binder.arena_index()))
    {
        reads.sort_unstable_by_key(|read| {
            (read.member.machine.arena_index(), read.binder.arena_index())
        });
    }
    for member in reads.chunk_by(|left, right| left.member == right.member) {
        bind_member(program, member)?;
    }
    Ok(true)
}

fn selected_defaults(
    program: &TypedTrees,
    demanded: Option<&DeclarationSelection>,
) -> Vec<SymbolHandle> {
    program
        .conformances()
        .iter()
        .flat_map(|conformance| &conformance.rows)
        .filter(|row| {
            row.source == ConformanceRowSource::TraitDefault
                && demanded.is_none_or(|d| d.contains(row.realization_machine))
        })
        .map(|row| row.realization_machine)
        .collect()
}

enum RootSet {
    Single(SymbolHandle),
    Many(DeclarationSelection),
}

impl RootSet {
    fn from_roots(roots: &[SymbolHandle]) -> Self {
        if let [single] = roots {
            Self::Single(*single)
        } else {
            Self::Many(DeclarationSelection::from_symbols(roots.iter().copied()))
        }
    }

    fn contains(&self, symbol: SymbolHandle) -> bool {
        match self {
            Self::Single(single) => *single == symbol,
            Self::Many(selection) => selection.contains(symbol),
        }
    }
}

fn reads(program: &TypedTrees, mut declarations: Vec<SymbolHandle>) -> Result<Vec<Read>, String> {
    let roots = RootSet::from_roots(&declarations);
    // Nested declarations have independent typed-tree rows, including when
    // their immediate parent is a state rather than another declaration.
    let mut position = 0;
    while let Some(&owner) = declarations.get(position) {
        declarations.extend(program.symbols.child_handles(owner).into_iter().flatten());
        position += 1;
    }
    let owners = collect_selected_program_operand_owners(
        program,
        DeclarationSelection::from_symbols(declarations),
    );
    let mut reads = Vec::new();
    let mut last_enclosing: Option<(SymbolHandle, SymbolHandle, Option<DefaultMember>)> = None;
    for (expression, owner) in owners.expression_occurrences() {
        let ExpressionNode::Name(path) = program.expression_table.expression(expression) else {
            continue;
        };
        let binder = path.symbol;
        if path.members.count() != 1 || path.static_application.is_valid() || !binder.is_valid() {
            continue;
        }
        let symbol = program.symbols.get(binder);
        if symbol.kind != SymbolKind::TypeParameter
            || !symbol.parent.is_valid()
            || program.symbols.get(symbol.parent).kind != SymbolKind::Trait
            || program.trait_definition_by_symbol(symbol.parent).is_none()
            || !program
                .data_type_parameter_by_symbol(binder)
                .is_some_and(|parameter| {
                    matches!(
                        parameter.kind,
                        TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
                    )
                })
        {
            continue;
        }
        let declaring = symbol.parent;
        let enclosed = match last_enclosing {
            Some((cached_owner, cached_declaring, cached_member))
                if cached_owner == owner && cached_declaring == declaring =>
            {
                cached_member
            }
            _ => {
                let member = enclosing_default(program, owner, declaring);
                last_enclosing = Some((owner, declaring, member));
                member
            }
        };
        if let Some(member) = enclosed
            && roots.contains(member.machine)
        {
            reads.push(Read {
                member,
                binder,
                expression,
            });
        }
    }
    if reads.len() > 1
        && !reads.windows(2).all(|pair| {
            (
                pair[0].expression.arena_index(),
                pair[0].expression.generation(),
            ) < (
                pair[1].expression.arena_index(),
                pair[1].expression.generation(),
            )
        })
    {
        reads.sort_unstable_by_key(|read| {
            (read.expression.arena_index(), read.expression.generation())
        });
        if reads.windows(2).any(|pair| {
            pair[0].expression == pair[1].expression && pair[0].member != pair[1].member
        }) {
            return Err("a default expression belongs to two selected implementations".into());
        }
        reads.dedup_by_key(|read| read.expression);
    }
    Ok(reads)
}

fn enclosing_default(
    program: &TypedTrees,
    mut owner: SymbolHandle,
    declaring: SymbolHandle,
) -> Option<DefaultMember> {
    while owner.is_valid() {
        let entry = program.symbols.get(owner);
        if entry.kind == SymbolKind::Machine
            && let Some((_, row)) = program.owned_conformance_realization(owner)
        {
            return (row.source == ConformanceRowSource::TraitDefault
                && row.declaring_trait == declaring)
                .then_some(DefaultMember {
                    machine: owner,
                    declaring,
                    requirement: row.requirement,
                });
        }
        owner = entry.parent;
    }
    None
}

fn resolve_member_binder(
    program: &TypedTrees,
    scope: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
    target_binder: SymbolHandle,
) -> Result<(usize, crate::source_state::data::TypeParameter), String> {
    let (binder_index, mut binder) = program
        .trait_type_parameters(scope.declaration)
        .iter()
        .enumerate()
        .find(|(_, binder)| binder.symbol == target_binder)
        .map(|(index, binder)| (index, binder.clone()))
        .ok_or("a default reads a value outside the declaring trait's telescope")?;
    if let TypeParameterKind::Const { type_reference }
    | TypeParameterKind::Value { type_reference } = &mut binder.kind
    {
        *type_reference = scope.argument_reference(program, *type_reference);
    }
    Ok((binder_index, binder))
}

fn bind_uses(
    program: &mut TypedTrees,
    uses: &[Read],
    binder: &crate::source_state::data::TypeParameter,
    argument: crate::source_state::types::TypeReferenceHandle,
    supplier: SymbolHandle,
) -> Result<(), String> {
    let argument = program.static_operand_from_type_reference(argument)?;
    let operand = match Operand::read(program, binder, &argument, supplier) {
        Ok(operand) => operand,
        // Keep an open argument for the source evaluation that will supply it.
        Err(Stop::Unserved(_)) => return Ok(()),
        Err(stop) => return Err(reason(stop)),
    };
    if let Some(value) = &operand.closed_value {
        for read in uses {
            value
                .materialize_into(program, read.expression)
                .map_err(reason)?;
        }
    } else if let Identity::Declaration(forwarded)
    | Identity::BoundCallable {
        machine: forwarded, ..
    } = operand.identity
    {
        let pairs = [(binder.symbol, forwarded)];
        let rebinding = SymbolRebinding::new(&pairs, &[]);
        for read in uses {
            program
                .expression_table
                .remap_symbols_in(read.expression, rebinding);
        }
    }
    Ok(())
}

fn bind_member(program: &mut TypedTrees, reads: &[Read]) -> Result<(), String> {
    let member = reads[0].member;
    let scope = program
        .owned_conformance_requirement_scope(member.machine, member.declaring, member.requirement)
        .ok_or("a copied default lost its applied requirement")?;
    let supplier = scope.argument_owner;
    let environment = scope.environment();
    if reads[0].binder == reads[reads.len() - 1].binder {
        let (binder_index, binder) = resolve_member_binder(program, &scope, reads[0].binder)?;
        let arguments = program.materialize_trait_application_arguments(&environment)?;
        let argument = *arguments
            .get(binder_index)
            .ok_or("a default reads a value outside the declaring trait's telescope")?;
        return bind_uses(program, reads, &binder, argument, supplier);
    }
    let mut matched_binders = Vec::new();
    for uses in reads.chunk_by(|left, right| left.binder == right.binder) {
        matched_binders.push(resolve_member_binder(program, &scope, uses[0].binder)?);
    }
    let arguments = program.materialize_trait_application_arguments(&environment)?;
    for (uses, (binder_index, binder)) in reads
        .chunk_by(|left, right| left.binder == right.binder)
        .zip(&matched_binders)
    {
        let argument = *arguments
            .get(*binder_index)
            .ok_or("a default reads a value outside the declaring trait's telescope")?;
        bind_uses(program, uses, binder, argument, supplier)?;
    }
    Ok(())
}

fn reason(stop: Stop) -> String {
    match stop {
        Stop::Unserved(message) => message.into_owned(),
        Stop::Rejected(message) => message,
        Stop::Defect(message) => message.into(),
    }
}

#[cfg(test)]
#[path = "default_arguments/tests.rs"]
mod tests;
