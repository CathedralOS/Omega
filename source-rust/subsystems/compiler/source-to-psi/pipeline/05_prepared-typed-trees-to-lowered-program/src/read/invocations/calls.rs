use crate::read::refuse_at;
/*
The call family of the reader: which callee a call names, the static
application and authored selection it must leave unused, and the call itself
with its arguments.
*/

mod callback_bindings;
pub(crate) mod installed_interrupts;
mod resident_index;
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
fn argument_source(argument: &Expression) -> SourceOrigin {
    match (&argument.kind, argument.source) {
        (ExpressionKind::Borrow { place, .. }, SourceOrigin::Unpositioned(_)) => place.source,
        _ => argument.source,
    }
}

mod collections;
mod native_borrows;

mod dispatch;
mod layout_and_borrows;
mod loans;
mod rigid;
mod selection;
mod signatures;
mod statements;
mod static_arguments;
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
