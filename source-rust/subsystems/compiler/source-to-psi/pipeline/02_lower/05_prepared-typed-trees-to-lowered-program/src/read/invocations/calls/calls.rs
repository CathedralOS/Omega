use crate::read::refuse_at;
use terminal_check_tables::{Refusal, RefusalReason, RefusalSite};
/*
The call family of the reader: which callee a call names, the static
application and authored selection it must leave unused, and the call itself
with its arguments.
*/

pub(in crate::read::invocations) fn identity(
    machine: MachineId,
    detail: impl Into<String>,
) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: RefusalSite::Machine(machine, Construct::Machine),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

#[path = "static_arguments/callback_bindings.rs"]
mod callback_bindings;
#[path = "primitives/installed_interrupts.rs"]
pub(crate) mod installed_interrupts;
#[path = "primitives/resident_index.rs"]
mod resident_index;
#[path = "primitives/resident_storage.rs"]
mod resident_storage;

use crate::body::Qualification;
use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::declaration_selection::ResolvedAuthoredCallBinding;
use crate::read::theorems::TheoremInput;
use crate::source_selections::{
    AuthoredDeclarationSelection, AuthoredDeclarationSelectionOccurrenceId,
};
use crate::source_state::expression::{
    BuildSelectionRequest, ExpressionHandle, ExpressionNode, StaticMachineArgument,
    TableCallExpression,
};
use crate::source_state::references::StaticArgumentCall;
use crate::source_state::statement::TableCall;
use crate::source_state::static_applications::StaticMachineApplicationHandle;
use crate::source_state::trait_definition::ConformanceCallMember;
use crate::source_state::types::TypeReferenceHandle;
use language_core::ReferenceAccess;
use semantic_vocabulary::MachineId;
use symbols::{SymbolHandle, SymbolKind};
use terminal_check_tables::{Checked, Construct};
use terminal_psi::StructuralAccess;

use crate::body::{CallTarget, Expression, ExpressionKind, Signature, ValueType};
use crate::read::authority::Access;
use crate::read::machine::ApplicationTypes;
use crate::read::storage_path::{names_storage, root_slot};
use crate::read::{Program, Slot, symbol_kind};
use crate::{SourceOrigin, Unserved};
use semantic_vocabulary::StructuralFieldId;
use terminal_psi::ResolvedStructuralPathSegment as Segment;

#[derive(Clone, Copy)]
pub(in crate::read) struct StaticInvocation<'a> {
    binder: SymbolHandle,
    target: SymbolHandle,
    application: StaticMachineApplicationHandle,
    authored_arguments: &'a [StaticMachineArgument],
    arguments: &'a [ExpressionHandle],
    selection: Option<AuthoredDeclarationSelectionOccurrenceId>,
    binding: Option<ResolvedAuthoredCallBinding>,
    pub(in crate::read) unsupported: bool,
    pub(in crate::read) conflicting_metadata: bool,
    pub(in crate::read) has_evidence_arguments: bool,
    runtime_receiver: bool,
    receiver: Option<SymbolHandle>,
}

enum CallBinding<'a> {
    Generic(Expression),
    Closed {
        reach: Option<StaticMachineTarget>,
        forwarded: Vec<(u32, u32)>,
        named: Option<NamedCallTarget<'a>>,
    },
}

enum NamedCallBody<'a> {
    Closed(SymbolHandle),
    SymbolicMap(Option<&'a [TypeReferenceHandle]>),
}

struct NamedCallTarget<'a> {
    body: NamedCallBody<'a>,
    member: ConformanceCallMember<'a>,
}

struct CallableParameterArguments {
    types: Vec<(SymbolHandle, ValueType)>,
    type_sources: Vec<(SymbolHandle, TypeReferenceHandle)>,
    values: Vec<semantic_vocabulary::ScalarTerm>,
}

/// The binder receipt authenticates the target; the retained occurrence
/// authenticates where its author was allowed to select it.
#[derive(Debug, Clone, Copy)]
pub(in crate::read) struct StaticMachineTarget {
    binder: SymbolHandle,
    position: u32,
    target: SymbolHandle,
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
}

/// An explicit borrow can lack its own source span. Point to the place the
/// caller actually lent when reporting an argument type error.
impl<'t> Program<'t> {
    pub(in crate::read) fn call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
    ) -> Checked<Expression> {
        self.call_from(id, slots, target, arguments, source, expected, None)
    }

    pub(in crate::read) fn call_selected(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
        selection: Option<StaticMachineTarget>,
    ) -> Checked<Expression> {
        self.call_selected_in_slot(
            id, slots, None, target, arguments, source, expected, selection,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::read) fn call_selected_in_slot(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        slot: Option<SymbolHandle>,
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
        selection: Option<StaticMachineTarget>,
    ) -> Checked<Expression> {
        self.call_from_in_slot(
            id, slots, slot, target, arguments, source, expected, selection,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn call_from(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
        selection: Option<StaticMachineTarget>,
    ) -> Checked<Expression> {
        self.call_from_in_slot(
            id, slots, None, target, arguments, source, expected, selection,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn call_from_in_slot(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        slot: Option<SymbolHandle>,
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
        selection: Option<StaticMachineTarget>,
    ) -> Checked<Expression> {
        if selection.is_some_and(|selection| selection.target != target) {
            return Err(identity(id, "static call changed its selected target"));
        }
        if !target.is_valid() {
            return Err(identity(id, "callee without a symbol"));
        }
        // Resolve executable entries to their machine owner. Trait requirements
        // also use state symbols, but keep their own signature identity.
        let target = if self.typed.machine_by_own_or_state_symbol(target).is_some() {
            self.call_target_symbol(id, target)?
        } else {
            target
        };
        match selection {
            Some(selection) => {
                let occurrence = self
                    .typed
                    .authored_declaration_selections()
                    .get(selection.occurrence)
                    .ok_or_else(|| {
                        identity(id, "static call argument lost its authored selection")
                    })?;
                self.visible_to_from(id, target, Some(*occurrence))?;
            }
            None => self.visible_to(id, target)?,
        }
        if let Some(fence) = self.atomic_fence(id, slots, target, arguments, source)? {
            return Ok(fence);
        }
        if let Some(observation) = self.byte_observation(id, slots, target, arguments, source)? {
            return Ok(observation);
        }
        if let Some((boundary, signature)) =
            self.read_slot_boundary_declaration(id, slot, target)?
        {
            return self.call_with_signature(
                id,
                slots,
                (
                    CallTarget::Boundary {
                        boundary,
                        installed_interrupt: None,
                    },
                    None,
                ),
                signature,
                arguments,
                source,
                expected,
            );
        }
        // The callee's formals are the arguments' expected types, so its
        // signature is read first; reading order is not evaluation order.
        if let Some(applied) = self.inherited_application_arguments(id, target)? {
            let callee = self.application(
                id,
                target,
                ApplicationTypes::Machine(applied.types, applied.type_sources),
            )?;
            let operands = self.const_operands(id, slots, &applied.values, source)?;
            self.call_of_values(
                id,
                slots,
                (callee.into(), None),
                arguments,
                source,
                expected,
                &operands,
                &applied.const_sources,
                &applied.lifetimes,
            )
        } else {
            let boundary_provider = selection.and_then(|selected| {
                let parameter = self.typed.data_type_parameter_by_symbol(selected.binder)?;
                let crate::source_state::data::TypeParameterKind::Machine {
                    contract:
                        crate::source_state::data::MachineParameterContract::Nominal {
                            trait_definition,
                            requirement,
                            ..
                        },
                } = &parameter.kind
                else {
                    return None;
                };
                self.typed
                    .trait_definition_by_symbol(*trait_definition)
                    .filter(|owner| owner.is_boundary)?;
                Some((*trait_definition, *requirement))
            });
            let callee = if let Some((declaring_trait, required)) = boundary_provider
                && let Some(declared) = self.typed.machine_by_symbol(target)
                && let Some((owner, conformed)) = self.conformer_requirement(id, declared)?
                && owner == declaring_trait
                && self.applies_requirement(conformed.symbol, required)
            {
                self.provider(target, owner, conformed.symbol)?
            } else {
                self.machine(target)?
            };
            self.call_of(
                id,
                slots,
                (callee.into(), None),
                arguments,
                source,
                expected,
            )
        }
    }
}

fn argument_source(argument: &Expression) -> SourceOrigin {
    match (&argument.kind, argument.source) {
        (ExpressionKind::Borrow { place, .. }, SourceOrigin::Unpositioned(_)) => place.source,
        _ => argument.source,
    }
}

#[path = "primitives/activation_claims.rs"]
mod activation_claims;
#[path = "primitives/collections.rs"]
mod collections;
#[path = "primitives/native_borrows.rs"]
mod native_borrows;

mod dispatch;
#[path = "primitives/layout_and_borrows.rs"]
mod layout_and_borrows;
mod loans;
#[path = "static_arguments/rigid.rs"]
mod rigid;
#[path = "targets/selection.rs"]
mod selection;
#[path = "targets/signatures.rs"]
mod signatures;
mod statements;
#[path = "static_arguments/static_arguments.rs"]
mod static_arguments;
#[path = "targets/targets.rs"]
mod targets;
#[cfg(test)]
mod tests;

use loans::lent_storage_is_untouched;

/// How a static value is written where `bound_scalar_value` reads it.
pub(in crate::read) enum StaticValue<'a> {
    /// The type reference a value argument is retained as.
    Reference(crate::source_state::types::TypeReferenceHandle),
    /// The written operand itself, where the call keeps no reference.
    Operand(&'a StaticMachineArgument),
}

impl From<crate::source_state::types::TypeReferenceHandle> for StaticValue<'_> {
    fn from(reference: crate::source_state::types::TypeReferenceHandle) -> Self {
        Self::Reference(reference)
    }
}

impl<'a> From<&'a StaticMachineArgument> for StaticValue<'a> {
    fn from(operand: &'a StaticMachineArgument) -> Self {
        Self::Operand(operand)
    }
}
