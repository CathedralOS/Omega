//! A default's ordinary value reads select the declaring trait's binders.
//! Close those reads in the selected map before its body is specialized.

use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::references::collect_program_operand_owners;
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

pub(crate) fn prepare(
    program: &mut TypedTrees,
    demanded: Option<&crate::source_state::references::DeclarationSelection>,
) -> Result<(), String> {
    let has_demanded_trait_default = program.conformances().iter().any(|conformance| {
        conformance.rows.iter().any(|row| {
            row.source == ConformanceRowSource::TraitDefault
                && demanded.is_none_or(|d| {
                    d.contains(row.realization_machine) || d.contains(conformance.symbol)
                })
        })
    });
    if !has_demanded_trait_default {
        return Ok(());
    }
    let mut reads = reads(program, demanded)?;
    reads.sort_by_key(|read| (read.member.machine.arena_index(), read.binder.arena_index()));
    for member in reads.chunk_by(|left, right| left.member == right.member) {
        bind_member(program, member)?;
    }
    Ok(())
}

fn reads(
    program: &TypedTrees,
    demanded: Option<&crate::source_state::references::DeclarationSelection>,
) -> Result<Vec<Read>, String> {
    let mut owners = None;
    let mut reads = Vec::new();
    for (expression, node) in program.expression_table.iter_expressions_from(0) {
        let ExpressionNode::Name(path) = node else {
            continue;
        };
        let binder = path.symbol;
        if path.members.count() != 1 || path.static_application.is_valid() || !binder.is_valid() {
            continue;
        }
        let symbol = program.symbols.get(binder);
        if symbol.kind != SymbolKind::TypeParameter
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
        let owners = owners.get_or_insert_with(|| collect_program_operand_owners(program));
        let mut selected = None;
        for owner in owners.expression_owners(expression) {
            if let Some(member) = enclosing_default(program, owner, symbol.parent)
                && demanded.is_none_or(|d| d.contains(member.machine))
                && selected
                    .replace(member)
                    .is_some_and(|previous| previous != member)
            {
                return Err("a default expression belongs to two selected implementations".into());
            }
        }
        if let Some(member) = selected {
            reads.push(Read {
                member,
                binder,
                expression,
            });
        }
    }
    Ok(reads)
}

fn enclosing_default(
    program: &TypedTrees,
    mut owner: SymbolHandle,
    declaring: SymbolHandle,
) -> Option<DefaultMember> {
    while owner.is_valid() {
        if let Some((_, row)) = program.owned_conformance_realization(owner) {
            return (row.source == ConformanceRowSource::TraitDefault
                && row.declaring_trait == declaring)
                .then_some(DefaultMember {
                    machine: owner,
                    declaring,
                    requirement: row.requirement,
                });
        }
        owner = program.symbols.get(owner).parent;
    }
    None
}

fn bind_member(program: &mut TypedTrees, reads: &[Read]) -> Result<(), String> {
    let member = reads[0].member;
    let scope = program
        .owned_conformance_requirement_scope(member.machine, member.declaring, member.requirement)
        .ok_or("a copied default lost its applied requirement")?;
    let mut binders = program.trait_type_parameters(scope.declaration).to_vec();
    for binder in &mut binders {
        if let TypeParameterKind::Const { type_reference }
        | TypeParameterKind::Value { type_reference } = &mut binder.kind
        {
            *type_reference = scope.argument_reference(program, *type_reference);
        }
    }
    let supplier = scope.argument_owner;
    let environment = scope.environment();
    let arguments = program.materialize_trait_application_arguments(&environment)?;
    for uses in reads.chunk_by(|left, right| left.binder == right.binder) {
        let (binder, argument) = binders
            .iter()
            .zip(&arguments)
            .find(|(binder, _)| binder.symbol == uses[0].binder)
            .ok_or("a default reads a value outside the declaring trait's telescope")?;
        let argument = program.static_operand_from_type_reference(*argument)?;
        let operand = match Operand::read(program, binder, &argument, supplier) {
            Ok(operand) => operand,
            // Keep an open argument for the source evaluation that will supply it.
            Err(Stop::Unserved(_)) => continue,
            Err(stop) => return Err(reason(stop)),
        };
        for read in uses {
            if let Some(value) = &operand.closed_value {
                let replacement = value.expression(program).map_err(reason)?;
                *program.expression_table.expression_mut(read.expression) = replacement;
            } else if let Identity::Declaration(forwarded)
            | Identity::BoundCallable {
                machine: forwarded, ..
            } = operand.identity
            {
                program.expression_table.remap_symbols_in(
                    read.expression,
                    SymbolRebinding::new(&[(binder.symbol, forwarded)], &[]),
                );
            }
        }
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
