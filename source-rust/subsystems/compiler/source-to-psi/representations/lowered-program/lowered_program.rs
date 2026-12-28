#![deny(clippy::wildcard_enum_match_arm)]
// Defines Stage 05's complete handoff to Stage 06 (`TerminalCompilation` and
// `PreparedCompilation`).
//
// `TerminalCompilation` either short-circuits with callable formation failures
// or a formation defect, or delivers a `PreparedCompilation` containing:
// - `closure`: the root lowered `Elaboration` (plus `further` refusal readings
//   collected after the first refusal so one run reports every unreadable machine).
// - `arrivals`: proof-only symbolic calls from installed arrivals to their
//   continuations.
// - `forms` and `witnesses`: demanded generic check forms and conformance
//   modules, linked to root selections via `selection_witnesses`.
// - `mathematics`: all mathematical declarations, inductive data, and laws for
//   the compilation assembled into one kernel signature.

// Scope boundary: this crate carries lowered forms, proof obligations, and
// source-to-machine correspondence only; it carries no Stage 06 checking
// verdict or publication authority.
#![forbid(unsafe_code)]

pub mod compilation;
pub mod mathematics;
pub mod names;
pub mod program;
mod tables;

use compilation::{
    CallableArrivalWitness, CallableFormationDefect, CallableFormationFailure, GenericForms,
};
use program::Elaboration;
use symbols::SymbolHandle;
pub use tables::*;

#[derive(Debug, Clone)]
pub enum TerminalCompilation {
    FormationFailures(Vec<CallableFormationFailure>),
    FormationDefect(CallableFormationDefect),
    Prepared(PreparedCompilation),
}

/// How the source selected the root of this lowered closure. Inspecting a
/// supplier preserves its incoming obligations for the actual composition.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RootPurpose {
    Execution,
    Inspection,
}

#[derive(Debug, Clone)]
pub struct PreparedCompilation {
    pub root_purpose: RootPurpose, // `Inspection` preserves incoming obligations for supplier composition.
    /// Exact fused Build provider bodies available to synchronization checking.
    /// Other providers remain pending until their installation is verified.
    pub synchronization_providers: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        semantic_vocabulary::MachineId,
    )>,

    pub closure: Checked<Elaboration>,
    /// Every refusal reading met after the one `closure` holds, in the order
    /// it met them: declarations first, then bodies by `MachineId`. Each is
    /// a verdict of its own, so one compilation names every machine the
    /// checker cannot read yet. Empty whenever `closure` is `Ok`.
    pub further: Vec<crate::Refusal>,
    /// Proof-only calls from each installed source arrival to its continuation.
    /// These never become executable or publishable closures.
    pub arrivals: Vec<Checked<CallableArrivalWitness>>,
    pub forms: Vec<GenericForms>,
    pub witnesses: Vec<Checked<Elaboration>>,
    /// Exact generated machine to template correspondence, fixed by preparation.
    pub specializations: arena::IdTable<MachineId, Option<SymbolHandle>>,
    /// Root selection position to its independently judged conformance module.
    pub selection_witnesses: Vec<(usize, usize)>,
    /// Every mathematical declaration of the subject, as one kernel signature.
    pub mathematics: mathematics::MathematicalSignature,
}

impl PreparedCompilation {
    pub fn new(root_purpose: RootPurpose, elaboration: Elaboration) -> Self {
        Self {
            root_purpose,
            synchronization_providers: Vec::new(),
            closure: Ok(elaboration),
            further: Vec::new(),
            arrivals: Vec::new(),
            forms: Vec::new(),
            witnesses: Vec::new(),
            specializations: arena::IdTable::default(),
            selection_witnesses: Vec::new(),
            mathematics: Default::default(),
        }
    }

    pub fn lowered_instruction_count(&self) -> u64 {
        let mut total = self
            .closure
            .as_ref()
            .map_or(0, Elaboration::lowered_instruction_count);
        for form_group in &self.forms {
            if let Ok(forms) = &form_group.forms {
                for form in forms {
                    total = total.saturating_add(form.lowered_instruction_count());
                }
            }
        }
        for elaboration in self.witnesses.iter().flatten() {
            total = total.saturating_add(elaboration.lowered_instruction_count());
        }
        total
    }
}

impl TerminalCompilation {
    pub fn lowered_instruction_count(&self) -> u64 {
        match self {
            Self::Prepared(prepared) => prepared.lowered_instruction_count(),
            Self::FormationFailures(_) | Self::FormationDefect(_) => 0,
        }
    }
}
