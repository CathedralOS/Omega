//! Stage 05 additive side-table translation cliff: lowers frozen [`SyntaxTrees`]
//! alongside Stage 02–04 additive side-tables directly into canonical Terminal Psi
//! ([`Elaboration`]) without cloning AST trees or allocating `TypedTrees`.
//!
//! Mirrors `source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower/lower_syntax.omg`
//! and `wiki/drafts/designs/compiler_pipeline_architecture.md`:
//! - Reads frozen `SyntaxTrees`, `DenseSyntaxIndex`, `ResolvedSideTable`, `TypedSideTable`,
//!   and `PreparedSideTable` by immutable reference.
//! - Uses Stage 04 folded constants, specializations (`SpecId`), per-specialization dense
//!   slices, and closed call targets directly without re-resolving or re-evaluating source.
//! - Reuses Stage 05's canonical `elaboration::lower_generic` emitter so Terminal Psi
//!   blocks, operations, obligations, storage plans, and affine cleanup are identical.
//! - Fails closed if any prior stage recorded a refusal or if a construct cannot be lowered.

mod bodies;
mod context;
mod declarations;

#[cfg(test)]
mod tests;

use prepared_source::side_table::{PreparedSideTable, SpecId};
use semantic_vocabulary::MachineId;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct};
use typed_trees::side_table::TypedSideTable;

use crate::{Unserved, refuse};

use self::bodies::lower_machine_bodies;
use self::context::SideTableContext;
use self::declarations::lower_declarations_and_signatures;

/// Borrowed read-only inputs for Stage 05 additive side-table lowering.
///
/// All frontend tables are dropped at the translation cliff once [`lower_from_side_tables`]
/// returns canonical Terminal Psi (`Elaboration`).
pub struct SideTableLoweringInput<'a> {
    pub syntax: &'a SyntaxTrees,
    pub dense_index: &'a DenseSyntaxIndex,
    pub resolved: &'a ResolvedSideTable,
    pub typed: &'a TypedSideTable,
    pub prepared: &'a PreparedSideTable,
    /// Optional entry specialization override; defaults to the first lowered machine (`MachineId(1)`).
    pub entry_specialization: Option<SpecId>,
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02–04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]).
pub fn lower_from_side_tables(input: SideTableLoweringInput<'_>) -> Checked<Elaboration> {
    let entry_fallback = MachineId::new(1).expect("entry machine id");

    // Fail closed if any upstream stage recorded a refusal.
    if !input.resolved.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Declaration("upstream Stage 02 ResolvedSideTable contains refusals"),
        ));
    }
    if !input.typed.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Typing("upstream Stage 03 TypedSideTable contains refusals"),
        ));
    }
    if !input.prepared.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Declaration("upstream Stage 04 PreparedSideTable contains refusals"),
        ));
    }

    let mut context = SideTableContext::new(
        input.syntax,
        input.dense_index,
        input.resolved,
        input.typed,
        input.prepared,
    );

    let signatures = lower_declarations_and_signatures(&mut context)?;
    if context.machine_plans.is_empty() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Machine("no machines available to lower from side-tables"),
        ));
    }

    let entry = if let Some(entry_spec) = input.entry_specialization {
        context.machine_for_spec(entry_spec).ok_or_else(|| {
            refuse(
                entry_fallback,
                Construct::Machine,
                Unserved::Machine("requested entry specialization was not lowered"),
            )
        })?
    } else {
        context.machine_plans[0].machine_id
    };

    let bodies = lower_machine_bodies(&context, &signatures)?;

    // Translation cliff: emit canonical Terminal Psi and drop all frontend side-tables.
    crate::elaboration::lower_generic(entry, &bodies, &signatures, &context.records, &[])
}
