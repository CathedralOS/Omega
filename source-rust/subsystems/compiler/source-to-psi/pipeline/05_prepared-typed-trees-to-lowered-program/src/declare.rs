/*
Each machine of a compilation's module is given the declaration identity
Terminal Psi requires of a source-produced body, so the module can be the
program a product is built from: the program-entry receipt finds the entry by
it, and native admission compares it with the entry the Build bound.

`wiki/spec/terminal-psi/product.md`: "Source-produced machine bodies retain a
portable checked declaration identity: exact-owner callable and initial
state, contract commitment, and optional specialization template/commitment."
`source-rust/subsystems/compiler/psi/artifact/wire/encoding.md` gives the row: the exact-owner machine,
initial state and semantic declaration, the parameter types, the callable and
the result type as identity-table entries, the 32-byte contract commitment,
and the published suspension and blocking Booleans.

Every identity is the one the typed trees fix for the declaration's symbol,
copied into the module's identity table in the text form that table holds,
exactly as a record type's is (`RecordType::identity`). These identities are
never formed from a name.

The contract commitment is a digest of the contract the lowered form
publishes for the machine: its callable identity, each formal's complete declared
type and binding mode, its complete result type (including lifetime relations),
the `requires` and `ensures` propositions and crash routes of its
`MachineContract`, and what its header says about
termination. Consumers compare this commitment only under its domain and
encoding; a digest from another contract representation is not interchangeable.

A machine this cannot state is left without a declaration and listed in
`Elaboration::undeclared` with the reason. That changes no verdict: the
module is judged as before, and `AcceptedClosure::publish` refuses a module
that lists one, because use it would publish a source-produced body with no
declaration identity.
*/

pub(crate) mod boundaries;
pub(crate) mod external_providers;
mod installed_interrupts;
pub mod provider_selections;
pub(crate) mod references;
mod requirement_applications;
mod selected;
use requirement_applications::RequirementApplicationSource;

use diagnostics::Diagnostic;
use std::hash::{Hash, Hasher};

use crate::source_state::{MachineInstantiation, TypedTrees};
use ::wire::digest_encoder::DomainDigestEncoder;
use arena::IdTable;
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_psi::{
    CheckedMachineCapture, CheckedMachineDeclaration, ClosedReachApplication, ClosedReachCapture,
    ClosedReachParameter, NominalDeclarationIdentity, TerminalIdentityTableBuilder,
    TerminalMachine,
};

use crate::{Elaboration, Signature};

mod content_contracts;

const COMMITMENT_DOMAIN: &[u8] = b"omega.lowered-machine-public-contract.v2\0";

/// Feeds the contract's structured fields into its domain-separated digest.
struct Commitment(DomainDigestEncoder);

impl Hasher for Commitment {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.raw(bytes);
    }
}

pub(crate) type BinderReach = Vec<(SymbolHandle, Option<Vec<semantic_vocabulary::ServiceId>>)>;

/// Bindings for the generated body or its enclosing map. Retain them until
/// the exact source template forms supply the application contract.
pub(crate) struct PreparedApplication {
    template: SymbolHandle,
    enclosing_capture: bool,
    authored_terminates: bool,
    forwarded_calls: Vec<terminal_psi::ClosedForwardedCall>,
    parameter_kinds: Vec<u8>,
    telescope: Vec<PreparedParameter>,
}

pub(crate) enum DeclarationError {
    Reason(&'static str),
    StaticReach(terminal_semantics::static_reach::DerivationError),
}

impl From<&'static str> for DeclarationError {
    fn from(reason: &'static str) -> Self {
        Self::Reason(reason)
    }
}

impl From<terminal_semantics::static_reach::DerivationError> for DeclarationError {
    fn from(error: terminal_semantics::static_reach::DerivationError) -> Self {
        Self::StaticReach(error)
    }
}

impl DeclarationError {
    pub(crate) fn into_refusal(
        self,
        diagnostic: MachineId,
        program: &crate::read::Program<'_>,
    ) -> terminal_check_tables::Refusal {
        let error = match self {
            Self::Reason(reason) => {
                return crate::refuse(
                    diagnostic,
                    terminal_check_tables::Construct::Machine,
                    crate::Unserved::Declaration(reason),
                );
            }
            Self::StaticReach(error) => error,
        };
        let machine = error.call.as_ref().map_or(diagnostic, |call| call.caller);
        let mut refusal = crate::refuse(
            machine,
            terminal_check_tables::Construct::Machine,
            crate::Unserved::Declaration(error.reason),
        );
        if let Some(call) = &error.call {
            if let Some(&caller) = program.symbols.get(call.caller) {
                refusal.detail.push_str(&format!(
                    " while deriving callback reach of `{}`",
                    program.typed.symbols.display_path(caller, "::"),
                ));
                refusal.source_span = program
                    .typed
                    .symbols
                    .symbol_provenance_source_span(caller)
                    .filter(|span| *span != source_text::SourceSpan::default());
            }
            if let Some(&callee) = program.symbols.get(call.callee) {
                refusal.detail.push_str(&format!(
                    "; called requirement `{}`",
                    program.typed.symbols.display_path(callee, "::"),
                ));
            }
            refusal.detail.push_str(&format!("; {call}"));
        }
        refusal
    }
}

enum PreparedDeclaration {
    Runtime(CheckedMachineDeclaration, Option<PreparedApplication>),
    Generic(terminal_check_tables::contracts::GenericCallableDeclaration),
}

enum PreparedParameter {
    Ready(ClosedReachParameter),
    Machine {
        selected: terminal_psi::TerminalIdentityIndex,
        template: Option<SymbolHandle>,
        bounds: CallbackBounds,
    },
}

#[derive(Debug, Clone)]
struct CallbackBounds {
    reach: Option<Vec<semantic_vocabulary::ServiceId>>,
    may_suspend: bool,
    may_block: bool,
    crashes: [bool; 2],
    terminates: bool,
}

impl CallbackBounds {
    fn admits(
        &self,
        reach: &[semantic_vocabulary::ServiceId],
        may_suspend: bool,
        may_block: bool,
        crashes: [bool; 2],
        terminates: bool,
    ) -> Result<(), &'static str> {
        if self.reach.as_ref().is_some_and(|upper| {
            reach
                .iter()
                .any(|service| upper.binary_search(service).is_err())
        }) {
            return Err("a selected static callback exceeds its authored reach bound");
        }
        if (may_suspend && !self.may_suspend) || (may_block && !self.may_block) {
            return Err("a selected static callback exceeds its operational bound");
        }
        if (crashes[0] && !self.crashes[0]) || (crashes[1] && !self.crashes[1]) {
            return Err("a selected static callback exceeds its crash bound");
        }
        if !terminates && self.terminates {
            return Err(
                "a selected static callback omits `terminates`, and its binder promises termination",
            );
        }
        Ok(())
    }
}

fn build_identity_remap(
    local: &TerminalIdentityTableBuilder,
    global: &mut TerminalIdentityTableBuilder,
) -> Vec<terminal_psi::TerminalIdentityIndex> {
    let mut remap = vec![terminal_psi::TerminalIdentityIndex::ABSENT];
    let mut index = 1u32;
    while let Some(text) = local.text(terminal_psi::TerminalIdentityIndex(index)) {
        remap.push(global.intern(text));
        index += 1;
    }
    remap
}

fn remap_index(
    remap: &[terminal_psi::TerminalIdentityIndex],
    index: terminal_psi::TerminalIdentityIndex,
) -> terminal_psi::TerminalIdentityIndex {
    remap.get(index.0 as usize).copied().unwrap_or(index)
}

fn remap_machine_declaration(
    remap: &[terminal_psi::TerminalIdentityIndex],
    declaration: &mut CheckedMachineDeclaration,
) {
    declaration.machine =
        NominalDeclarationIdentity::new(remap_index(remap, declaration.machine.identity()));
    declaration.state =
        NominalDeclarationIdentity::new(remap_index(remap, declaration.state.identity()));
    declaration.semantic_declaration = remap_index(remap, declaration.semantic_declaration);
    for ty in &mut declaration.parameter_types {
        *ty = remap_index(remap, *ty);
    }
    declaration.callable = remap_index(remap, declaration.callable);
    declaration.result_type = remap_index(remap, declaration.result_type);
    if let Some(specialization) = &mut declaration.specialization {
        specialization.template_entry = NominalDeclarationIdentity::new(remap_index(
            remap,
            specialization.template_entry.identity(),
        ));
        specialization.template =
            NominalDeclarationIdentity::new(remap_index(remap, specialization.template.identity()));
        specialization.template_callable = remap_index(remap, specialization.template_callable);
        specialization.template_semantic_declaration =
            remap_index(remap, specialization.template_semantic_declaration);
    }
}

use crate::source_state::service_declarations::service_declaration_commitment;

mod boundary_contracts;
mod boundary_sources;
mod machines;
mod providers;
mod specializations;

pub(crate) use boundary_contracts::{
    Published, boundary, invocation_local, nominal, semantic_identity, trait_requirement,
};
use boundary_contracts::{
    commit_structural_guarantees, declaration_contract_commitment, requirement_application,
};
pub(crate) use boundary_sources::{
    BoundaryDeclarationSource, boundary_operator_source, boundary_source,
    intrinsic_boundary_source, provider_declaration,
};
pub(crate) use machines::declare;
pub(crate) use providers::{access_caller_route, provider_candidates};
use providers::{application, declaration};
pub(crate) use specializations::{
    TemplateCommitments, close_specializations, close_specializations_with_bases,
    template_commitment_for,
};
