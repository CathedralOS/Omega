//! Read static interrupt installations into lowered call metadata.
//!
//! `X86StaticInterruptScope::run` carries two sealed metadata operands in
//! addition to its ordinary type, callback and constant parameters: the closed
//! registrar requirement application and the timer's `PrivateCallbackSlot`.
//! Stage 04 prepares both on closed specializations; Stage 05 authenticates
//! them, checks every registrar callback against its declared requirement and
//! retains the exact identities for publication into Terminal Psi.

use super::identity;
use crate::read::Program;
use crate::source_state::data::{MachineParameterContract, TypeParameterKind};
use crate::source_state::expression::InstalledInterruptOperationRequest;
use crate::source_state::static_applications::StaticMachineBindingValue;
use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationArguments};
use language_core::sealed_intrinsics::SealedIntrinsic;
use language_core::static_interrupts::StaticInterruptOperation;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

#[derive(Debug, Clone)]
pub(crate) struct SourceInstalledCallback {
    pub static_machine_ordinal: u32,
    pub boundary: BoundaryMachineId,
    pub calling_owner_application: String,
    pub body: MachineId,
}

#[derive(Debug, Clone)]
pub(crate) struct SourceInstalledInterrupt {
    pub registrar_boundary: BoundaryMachineId,
    pub registrar_template: SymbolHandle,
    pub registrar_owner: SymbolHandle,
    pub registrar_application: String,
    pub registrar_declaring_application: String,
    pub registrar_arguments: Vec<String>,
    pub registrar_lifetimes: Vec<String>,
    pub slot_declaration: String,
    pub slot_commitment: [u8; 32],
    pub slot_encoding: Vec<u8>,
    pub callbacks: Vec<SourceInstalledCallback>,
}

impl Program<'_> {
    pub(super) fn is_static_interrupt_install(&self, target: SymbolHandle) -> bool {
        let machine = self
            .typed
            .machine_by_own_or_state_symbol(target)
            .map_or(target, |machine| machine.symbol);
        self.typed.sealed_callable(machine)
            == Some(SealedIntrinsic::StaticInterrupt(
                StaticInterruptOperation::Install,
            ))
    }

    pub(super) fn read_installed_interrupt(
        &mut self,
        caller: MachineId,
        target: SymbolHandle,
        request: &InstalledInterruptOperationRequest,
    ) -> Checked<usize> {
        let foreign = |what| identity(caller, what);
        if !self.is_static_interrupt_install(target) {
            return Err(foreign(
                "installed interrupt metadata does not belong to the sealed installer",
            ));
        }
        let registrar_trait = self
            .typed
            .trait_definition_by_symbol(request.registrar_trait)
            .ok_or_else(|| foreign("installed interrupt registrar lost its receiving trait"))?;
        self.visible_declaration_to(caller, registrar_trait.symbol, registrar_trait.is_public)?;
        let registrar_selection = if let Some(occurrence) = request.registrar_selection {
            let selection = self
                .typed
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| {
                    foreign("installed interrupt registrar lost its authored selection")
                })?;
            Some(*selection)
        } else {
            None
        };
        let prepared = request
            .prepared
            .as_deref()
            .ok_or_else(|| foreign("installed interrupt operation has no prepared registrar"))?;
        self.visible_to_from(caller, prepared.target, registrar_selection)?;
        prepared
            .timer_slot
            .validate_identity_encoding()
            .map_err(|reason| identity(caller, reason))?;
        let receiving_scope = prepared
            .receiving_scope
            .scope(self.typed)
            .ok_or_else(|| foreign("installed interrupt registration lost its receiving scope"))?;
        if receiving_scope.declaration.is_boundary {
            self.require_boundary_parent_contract(caller, &receiving_scope)?;
        }
        let registrar_owner = receiving_scope.declaration.symbol;
        let registrar_application = receiving_scope
            .portable_application_identity(self.typed)
            .and_then(|identity| self.typed.type_identity_text(identity))
            .filter(|text| !text.is_empty())
            .ok_or_else(|| foreign("installed interrupt registrar lost its trait application"))?;
        let trait_params = self
            .typed
            .trait_type_parameters(receiving_scope.declaration);
        let registrar_arguments = if trait_params.is_empty() {
            Vec::new()
        } else {
            let mut arguments = Vec::with_capacity(trait_params.len());
            for parameter in trait_params {
                let text = receiving_scope
                    .portable_parameter_identity(self.typed, parameter.symbol)
                    .and_then(|identity| self.typed.type_identity_text(identity))
                    .filter(|text| !text.is_empty())
                    .ok_or_else(|| {
                        foreign("installed interrupt registrar lost a trait type argument")
                    })?;
                arguments.push(text);
            }
            arguments
        };
        let raw_lifetimes = receiving_scope
            .portable_lifetime_arguments(self.typed)
            .ok_or_else(|| foreign("installed interrupt registrar lost its lifetime arguments"))?;
        let registrar_lifetimes = if raw_lifetimes.is_empty() {
            Vec::new()
        } else {
            let mut lifetimes = Vec::with_capacity(raw_lifetimes.len());
            for identity in raw_lifetimes {
                let text = self
                    .typed
                    .type_identity_text(identity)
                    .filter(|text| !text.is_empty())
                    .ok_or_else(|| {
                        foreign("installed interrupt registrar lost a lifetime argument identity")
                    })?;
                lifetimes.push(text);
            }
            lifetimes
        };
        let closed = self
            .typed
            .closed_requirement_application(prepared.target)
            .ok_or_else(|| foreign("installed interrupt registrar has no closed requirement"))?;
        let registrar_template = closed.template;
        let declaring_scope = receiving_scope
            .declaring_scope(self.typed, closed.declaring_trait)
            .ok_or_else(|| {
                foreign("installed interrupt registrar is outside its receiving trait")
            })?;
        let registrar_declaring_application = declaring_scope
            .portable_application_identity(self.typed)
            .and_then(|identity| self.typed.type_identity_text(identity))
            .filter(|text| !text.is_empty())
            .ok_or_else(|| {
                foreign("installed interrupt registrar lost its declaring trait application")
            })?;
        let Some((registrar_boundary, _)) =
            self.read_boundary_declaration(caller, prepared.target)?
        else {
            return Err(foreign(
                "installed interrupt registrar has no boundary declaration",
            ));
        };
        // Check every supplied interrupt handler against its declared callback
        // contract through the ordinary callback-conformance path.
        self.requirement_callbacks(caller, prepared.target, prepared.application)?;
        let callbacks = self.collect_installed_callbacks(caller, &closed, prepared.application)?;
        if callbacks.is_empty() {
            return Err(foreign(
                "installed interrupt registrar has no static callback bindings",
            ));
        }
        let index = self.installed_interrupts.len();
        self.installed_interrupts.push(SourceInstalledInterrupt {
            registrar_boundary,
            registrar_template,
            registrar_owner,
            registrar_application,
            registrar_declaring_application,
            registrar_arguments,
            registrar_lifetimes,
            slot_declaration: prepared.timer_slot.declaration_identity.clone(),
            slot_commitment: prepared.timer_slot.application_commitment,
            slot_encoding: prepared.timer_slot.application_encoding.to_vec(),
            callbacks,
        });
        Ok(index)
    }

    /// Record admitted native callbacks declared on a closed boundary
    /// requirement (`native callback name from Selected`) so publication emits
    /// their `TerminalCallbackApplication` rows at each registrar call site.
    pub(in crate::read) fn record_native_callback_boundary(
        &mut self,
        caller: MachineId,
        boundary: BoundaryMachineId,
        target: SymbolHandle,
    ) -> Checked<()> {
        let foreign = |what| identity(caller, what);
        let closed = self
            .typed
            .closed_requirement_application(target)
            .ok_or_else(|| {
                foreign("native callback registrar has no closed requirement application")
            })?;
        let callbacks = self.collect_installed_callbacks(caller, &closed, closed.application)?;
        if callbacks.is_empty() {
            return Err(foreign(
                "native callback registrar has no static callback bindings",
            ));
        }
        self.native_callback_boundaries.push((boundary, callbacks));
        Ok(())
    }

    fn collect_installed_callbacks(
        &mut self,
        caller: MachineId,
        closed: &crate::source_state::ClosedRequirementApplication,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) -> Checked<Vec<SourceInstalledCallback>> {
        let foreign = |what| identity(caller, what);
        let lexical_owner = self
            .typed
            .expression_table
            .static_machine_application(application)
            .lexical_owner;
        let actuals = self
            .typed
            .expression_table
            .static_machine_application_bindings(application);
        let mut callbacks = Vec::new();
        let mut static_machine_ordinal = 0u32;
        for (formal, binding) in closed.invocation_contract_parameters.iter().zip(actuals) {
            let TypeParameterKind::Machine { contract } = &formal.kind else {
                continue;
            };
            let ordinal = static_machine_ordinal;
            static_machine_ordinal = static_machine_ordinal.checked_add(1).ok_or_else(|| {
                foreign("installed interrupt registrar callback ordinal overflow")
            })?;
            let StaticMachineBindingValue::Machine(selected) = &binding.value else {
                return Err(foreign(
                    "installed interrupt callback has no selected machine",
                ));
            };
            let MachineParameterContract::Nominal {
                receiving_trait,
                receiving_arguments,
                trait_definition,
                requirement,
                trait_arguments,
                ..
            } = contract
            else {
                return Err(foreign(
                    "installed interrupt callback must name a boundary trait requirement",
                ));
            };
            let (owner_symbol, owner_arguments) = nominal_callback_owner(
                *receiving_trait,
                receiving_arguments,
                *trait_definition,
                trait_arguments,
            );
            let owner_trait = self
                .typed
                .trait_definition_by_symbol(owner_symbol)
                .ok_or_else(|| {
                    foreign("installed interrupt callback lost its declaring boundary trait")
                })?;
            let callback_scope = if owner_arguments.is_empty() {
                AppliedTraitScope::abstract_scope(owner_trait)
            } else {
                AppliedTraitScope::new(
                    self.typed,
                    owner_trait,
                    TraitApplicationArguments {
                        lexical_owner,
                        enclosing_data_applications: &[],
                        arguments: owner_arguments,
                        lifetimes: &[],
                    },
                )
                .ok_or_else(|| {
                    foreign("installed interrupt callback lost its applied trait scope")
                })?
            };
            if owner_trait.is_boundary {
                self.require_boundary_parent_contract(caller, &callback_scope)?;
            }
            let calling_owner_application = callback_scope
                .portable_application_identity(self.typed)
                .and_then(|identity| self.typed.type_identity_text(identity))
                .filter(|text| !text.is_empty())
                .ok_or_else(|| {
                    foreign("installed interrupt callback lost its calling owner application")
                })?;
            let Some((inbound_boundary, _)) =
                self.read_boundary_declaration(caller, *requirement)?
            else {
                return Err(foreign(
                    "installed interrupt callback requirement is not a boundary declaration",
                ));
            };
            let target_machine = self.entered_machine(selected.symbol).ok_or_else(|| {
                foreign("installed interrupt callback has no declared machine body")
            })?;
            let body = self.provider(target_machine, *trait_definition, *requirement)?;
            callbacks.push(SourceInstalledCallback {
                static_machine_ordinal: ordinal,
                boundary: inbound_boundary,
                calling_owner_application,
                body,
            });
        }
        Ok(callbacks)
    }
}

fn nominal_callback_owner<'a>(
    receiving_trait: SymbolHandle,
    receiving_arguments: &'a [crate::source_state::types::TypeReferenceHandle],
    trait_definition: SymbolHandle,
    trait_arguments: &'a [crate::source_state::types::TypeReferenceHandle],
) -> (
    SymbolHandle,
    &'a [crate::source_state::types::TypeReferenceHandle],
) {
    if receiving_trait.is_valid() {
        (receiving_trait, receiving_arguments)
    } else {
        (trait_definition, trait_arguments)
    }
}

#[cfg(test)]
mod tests {
    use super::nominal_callback_owner;
    use crate::read::Program;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::InstalledInterruptOperationRequest;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::{BoundaryMachineId, MachineId};
    use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    #[test]
    fn nominal_callback_owner_prefers_valid_receiving_trait_over_declaring_supertrait() {
        let receiving = SymbolHandle::from_parts(7, 1);
        let declaring = SymbolHandle::from_parts(3, 1);
        assert_eq!(
            nominal_callback_owner(receiving, &[], declaring, &[]).0,
            receiving
        );
        assert_eq!(
            nominal_callback_owner(SymbolHandle::invalid(), &[], declaring, &[]).0,
            declaring
        );
    }

    #[test]
    fn installed_interrupt_and_native_callback_boundaries_report_corrupt_handoffs_as_foreign_identity()
     {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let target = builder
            .insert_children(
                root,
                [(SymbolKind::Machine, SymbolNameRef::Static("plain"))],
            )
            .handle_at(0);
        let typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero");

        let request = InstalledInterruptOperationRequest {
            prepared: None,
            registrar_selection: None,
            registrar_trait: SymbolHandle::invalid(),
            registrar: Default::default(),
            timer_slot: Default::default(),
        };
        let not_installer = program
            .read_installed_interrupt(id, target, &request)
            .expect_err("non-installer target must be ForeignIdentity");
        assert_eq!(not_installer.reason, RefusalReason::ForeignIdentity);

        let no_closed = program
            .record_native_callback_boundary(
                id,
                BoundaryMachineId::new(1).expect("nonzero"),
                target,
            )
            .expect_err("missing closed requirement application must be ForeignIdentity");
        assert_eq!(no_closed.reason, RefusalReason::ForeignIdentity);
    }
}
