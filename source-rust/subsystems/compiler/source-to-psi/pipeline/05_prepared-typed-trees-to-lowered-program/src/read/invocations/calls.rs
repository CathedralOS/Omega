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

mod native_borrows;

impl<'t> Program<'t> {
    /// An applied signature can only describe the call that owns its source operands.
    fn owns_call_arguments(
        &self,
        id: MachineId,
        application: StaticMachineApplicationHandle,
        declaration: SymbolHandle,
        arguments: &[StaticMachineArgument],
    ) -> bool {
        let table = &self.typed.expression_table;
        let owner = table.static_machine_application(application);
        let caller = self
            .typed
            .machine_by_symbol(owner.lexical_owner)
            .or_else(|| self.typed.machine_holding_state(owner.lexical_owner));
        caller.is_some_and(|caller| self.symbols.get(id) == Some(&caller.symbol))
            && owner.binding_declaration == declaration
            && (arguments.is_empty()
                || arguments == table.static_machine_application_arguments(application))
    }

    /// A prepared static tuple binds a type parameter once in this occurrence.
    fn bound_type_argument(
        &self,
        application: StaticMachineApplicationHandle,
        parameter: SymbolHandle,
    ) -> Option<TypeReferenceHandle> {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        let bindings = self
            .typed
            .expression_table
            .static_machine_application_bindings(application);
        let mut selected = bindings
            .iter()
            .filter(|binding| binding.parameter == parameter);
        match (selected.next(), selected.next()) {
            (Some(binding), None) => match binding.value {
                StaticMachineBindingValue::Type(reference) => Some(reference),
                _ => None,
            },
            _ => None,
        }
    }

    /// Read a declaration without granting invocation authority. Actual
    /// calls check visibility before using this same retained boundary row.
    pub(in crate::read) fn boundary_declaration(
        &mut self,
        diagnostic: MachineId,
        target: SymbolHandle,
    ) -> Checked<semantic_vocabulary::BoundaryMachineId> {
        self.read_boundary_declaration(diagnostic, target)?
            .map(|(id, _)| id)
            .ok_or_else(|| {
                refuse_at(
                    diagnostic,
                    Unserved::Call("target has no exact boundary declaration"),
                )
            })
    }

    /// An authored call has no unspent static application. Stage 04 may
    /// retain the exact application which already selected a closed callee;
    /// otherwise no arguments, bindings or other static features may remain.
    pub(in crate::read) fn applies_nothing(
        &self,
        id: MachineId,
        target: SymbolHandle,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        machine_arguments: &[crate::source_state::expression::StaticMachineArgument],
    ) -> Checked<()> {
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        if !machine_arguments.is_empty() {
            return unserved("static machine arguments");
        }
        if !target.is_valid() {
            return unserved("callee without a declaration symbol");
        }
        // Stage 04 spends a requirement's own static arguments by selecting
        // its closed signature. The application remains as exact source
        // provenance, including equivalent tuples interned to that signature.
        if self.typed.closed_requirement_application(target).is_some() {
            self.typed
                .require_closed_requirement_call_application(target, application)
                .map_err(|reason| refuse_at(id, Unserved::Call(reason)))?;
            return Ok(());
        }
        if self.boundary_application_is_empty(id, target, application)? {
            return Ok(());
        }
        if !application.is_valid() {
            return Ok(());
        }
        // Equal applications may share one generated body. Each caller still
        // owes visibility for its own selections, including a cached instance.
        for argument in self
            .typed
            .expression_table
            .static_machine_application_arguments(application)
        {
            self.static_argument_selections(id, argument)?;
        }
        let application = self
            .typed
            .expression_table
            .static_machine_application(application);
        // Stage 04 closes a static application by generating the machine it
        // selects: the call then targets that generated machine, whose
        // retained application records the declaration registered. Such a
        // callee has no parameter left to apply (`machine_shape` refuses one
        // that has), so the application's arguments are already spent.
        let generated = self
            .typed
            .executable_callable_template(target)
            .map_err(|what| refuse_at(id, Unserved::Call(what)))?;
        if let Some(generated) = generated
            && self.instantiates_callable(target, application.registration_operation)
            && self.closes_rigid_parameters_only(application.registration_operation)
            && self.closes_rigid_parameters_only(generated)
        {
            return Ok(());
        }
        if !application.arguments.is_empty() || !application.selected_machine_arguments.is_empty() {
            return unserved("static application arguments");
        }
        if !application.input_selections.is_empty() {
            return unserved("static application input selections");
        }
        if !application.bindings.is_empty() {
            return unserved("static application bindings");
        }
        if !application.lifetime_bindings.is_empty() {
            return unserved("static application lifetime bindings");
        }
        if application.conformance_selection.is_some() {
            return unserved("static application conformance");
        }
        if application.callable_contract_source.is_valid() {
            return unserved("static application contract source");
        }
        // The registered operation of an ordinary call is the callee: its
        // machine symbol or its one state's symbol (stage 04 records the
        // entry state), or the exact mathematical/builtin declaration the
        // proof reader selected. Other identities remain static or captured.
        let registration = application.registration_operation;
        let owner = if self.typed.trait_machine_signature(target).is_some() {
            target
        } else {
            match self.typed.symbols.get(target).kind {
                SymbolKind::State => self.typed.symbols.get(target).parent,
                SymbolKind::Machine
                | SymbolKind::MathematicalDefinition
                | SymbolKind::BuiltinFunction => target,
                other => {
                    return Err(refuse_at(id, Unserved::Call(symbol_kind(other))));
                }
            }
        };
        if registration.is_valid() && registration != target && registration != owner {
            let state = self
                .typed
                .machine_by_symbol(owner)
                .and_then(|machine| self.typed.machine_states.span(machine.states))
                .and_then(|states| states.as_array::<1>())
                .map(|[state]| state.symbol);
            if state != Some(registration) {
                let enclosing = self
                    .typed
                    .machine_instantiation(owner)
                    .map_err(|what| refuse_at(id, Unserved::Call(what)))?;
                let caller = self.symbols.get(id).copied();
                let same_application = enclosing.zip(caller).is_some_and(|(selected, caller)| {
                    let authored = self.typed.lifetime_declaration_owner(caller);
                    self.typed
                        .machine_instantiation_path(caller, authored)
                        .is_some_and(|path| {
                            path.iter().any(|frame| {
                                frame.binding_application() == selected.binding_application()
                            })
                        })
                });
                if !self.instantiates_callable(target, registration) {
                    return unserved("static application registers another declaration");
                }
                if !same_application {
                    return unserved("nested call belongs to another enclosing application");
                }
            }
        }
        Ok(())
    }

    /// Read the exact executable selected by an ordinary retained application.
    /// Unspent static arguments stay subject to the ordinary call floor.
    pub(in crate::read) fn ordinary_application_target(
        &self,
        id: MachineId,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) -> Checked<SymbolHandle> {
        let table = &self.typed.expression_table;
        if !table.static_machine_application_is_valid(application) {
            return Err(refuse_at(
                id,
                Unserved::Call("selected ordinary application is absent"),
            ));
        }
        let registered = table
            .static_machine_application(application)
            .registration_operation;
        let target = self.entered_machine(registered).ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Call("selected ordinary application has no machine body"),
            )
        })?;
        self.applies_nothing(id, registered, application, &[])?;
        Ok(target)
    }

    /// A finite alternative still checks a generic declaration's body. Its
    /// type bindings happen to be concrete; calls use the same generic
    /// contracts as a form whose binders remain rigid.
    fn checking_generic_entry(&self, id: MachineId) -> bool {
        ((self.rigid || self.alternative.is_some())
            && (id.get() == 1
                || self
                    .symbols
                    .get(id)
                    .and_then(|symbol| self.typed.machine_by_symbol(*symbol))
                    .and_then(|machine| self.generic_parameters(id, machine).ok())
                    .is_some_and(|parameters| {
                        parameters
                            .iter()
                            .any(|parameter| self.generic_binders.contains(&parameter.symbol))
                    })))
            || self.applied.binary_search_by_key(&id, |row| row.0).is_ok()
    }

    /// Whether every generic parameter of `declared`, a machine or its entry
    /// state, is an implementation, value or type parameter. Only such a
    /// declaration's generated machines are read. Each is a closed machine:
    /// selecting an implementation changes which machine a call names,
    /// binding a value parameter puts a literal where the body named the
    /// binder, and a type argument puts a concrete type where it named the
    /// parameter. What such a machine still holds that the subset does not
    /// serve (a type equation in a clause, for one) is refused where it is
    /// read.
    fn closes_rigid_parameters_only(&self, declared: SymbolHandle) -> bool {
        let owner = match self.typed.symbols.get(declared).kind {
            SymbolKind::State => self.typed.symbols.get(declared).parent,
            _ => declared,
        };
        self.typed.machine_by_symbol(owner).is_some_and(|machine| {
            // An implementation parameter is a conformance bound; where
            // the typed trees also list it as a parameter, its kind says so.
            let parameters = self.typed.machine_type_parameters(machine);
            // Lifetime parameters remain on the shared signature. The
            // ordinary call still matches every argument and result region
            // in `call_of`; they require no further code selection here.
            (!parameters.is_empty() || !machine.conformance_bounds.is_empty())
                && parameters.iter().all(|parameter| {
                    matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Implementation
                            | crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                            | crate::source_state::data::TypeParameterKind::Type
                            | crate::source_state::data::TypeParameterKind::Machine {
                                contract: crate::source_state::data::MachineParameterContract::Structural(
                                    _
                                )
                                    | crate::source_state::data::MachineParameterContract::Nominal { .. },
                            }
                    )
                })
        })
    }

    /// The machine a symbol enters: a machine itself, or the machine whose
    /// one state the symbol is. `None` for anything else, including a state
    /// of a machine with several.
    pub(in crate::read) fn entered_machine(&self, symbol: SymbolHandle) -> Option<SymbolHandle> {
        if !self.typed.symbols.symbols().nodes().is_valid(symbol) {
            return None;
        }
        match self.typed.symbols.get(symbol).kind {
            SymbolKind::Machine => Some(symbol),
            SymbolKind::State => {
                let parent = self.typed.symbols.get(symbol).parent;
                let machine = self.typed.machine_by_symbol(parent)?;
                match self.typed.machine_states.span(machine.states)?.as_array() {
                    Some([state]) if state.symbol == symbol => Some(parent),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Copied lexical declarations may be applied again at their independent
    /// binders. Authenticate the complete recorded path, including each entry
    /// correspondence, instead of accepting only the immediately preceding copy.
    fn instantiates_callable(&self, selected: SymbolHandle, original: SymbolHandle) -> bool {
        let (Some(instance), Some(template)) = (
            self.entered_machine(selected),
            self.entered_machine(original),
        ) else {
            return false;
        };
        match self.typed.symbols.get(original).kind {
            SymbolKind::Machine => self
                .typed
                .machine_instantiation_path(instance, template)
                .is_some(),
            SymbolKind::State => {
                let entry = if self.typed.symbols.get(selected).kind == SymbolKind::State {
                    Some(selected)
                } else {
                    self.typed
                        .machine_by_symbol(instance)
                        .and_then(|machine| self.typed.machine_states(machine).first())
                        .map(|state| state.symbol)
                };
                entry.is_some_and(|entry| {
                    self.typed
                        .instantiated_machine_state_matches(instance, template, original, entry)
                })
            }
            _ => false,
        }
    }

    /// A boundary trait qualifier identifies its exact requirement; it adds
    /// no receiver or argument (machines.md, "Static declarations and
    /// explicit state"). Ordinary module qualification is already resolved
    /// in the target symbol and does not use this receiver-shaped route.
    pub(in crate::read) fn names_requirement(
        &self,
        target: SymbolHandle,
        qualifier: SymbolHandle,
    ) -> bool {
        self.names_boundary_carrier(target, qualifier)
    }

    /// The checked named row retains its public requirement and exact body
    /// demand. An ordinary selected machine keeps its own contract; the call
    /// separately names the public contract it must establish.
    fn named_call_target(
        &self,
        id: MachineId,
        call: StaticArgumentCall<'_>,
        member: ConformanceCallMember<'t>,
    ) -> Checked<NamedCallTarget<'t>> {
        let owner = member.implementation;
        let row = member.row;
        self.visible_to(id, row.requirement)?;
        self.visible_declaration_to(id, owner.symbol, owner.is_public)?;
        let template = row.realization_machine;
        if owner.type_parameters.is_empty() {
            let body = self.selected_member_instance(id, call, template, row.requirement)?;
            return Ok(NamedCallTarget {
                body: NamedCallBody::Closed(body),
                member,
            });
        }
        let unserved = |what| refuse_at(id, Unserved::Call(what));
        if !self
            .typed
            .expression_table
            .static_machine_application_is_valid(call.application())
        {
            return Err(unserved("named map call lost its supplied application"));
        }
        let source = self
            .typed
            .expression_table
            .static_machine_application(call.application());
        let source_machine = self
            .typed
            .machine_by_own_or_state_symbol(source.lexical_owner)
            .map(|machine| machine.symbol);
        let caller = self
            .symbols
            .get(id)
            .and_then(|symbol| self.typed.machine_by_own_or_state_symbol(*symbol))
            .ok_or_else(|| unserved("named map call lost its caller"))?
            .symbol;
        if source_machine != Some(caller) {
            return Err(unserved(
                "named application changed its actual calling owner",
            ));
        }
        let written = match call {
            StaticArgumentCall::Expression(_, call) if call.requirement_application.is_valid() => {
                Some(call.requirement_application)
            }
            _ => None,
        };
        let symbolic = match written {
            Some(reference) if self.rigid
                && !crate::source_state::domain::index_argument_is_closed_with_substitutions(self.typed, reference, &[]) => {
                let crate::source_state::types::TypeReferenceNode::Generic { base_symbol, arguments, .. } = self.typed.type_reference_table.type_reference(reference) else {
                    return Err(unserved("symbolic map call lost its constructor"));
                };
                if *base_symbol != owner.symbol {
                    return Err(unserved("symbolic map call changed its constructor"));
                }
                Some(NamedCallBody::SymbolicMap(Some(self.typed.type_reference_table.type_reference_handles(*arguments))))
            }
            None if self.shares_enclosing_map(id, template) => Some(NamedCallBody::SymbolicMap(None)),
            _ => None,
        };
        if let Some(body) = symbolic {
            if self
                .typed
                .trait_definition_by_symbol(row.declaring_trait)
                .is_some_and(|trait_| trait_.is_boundary)
            {
                return Err(unserved("a boundary requirement needs its provider slot"));
            }
            return Ok(NamedCallTarget { body, member });
        }
        let missing = || unserved("named map body has no prepared capture");
        let handle = self
            .shared
            .captures
            .get(self.typed, caller, call)
            .map_err(|error| unserved(error.detail()))?
            .ok_or_else(missing)?;
        let group = self.typed.captured_machine_applications.get(handle);
        let capture = group
            .declaration(template)
            .map_err(unserved)?
            .ok_or_else(missing)?;
        if self
            .typed
            .captured_conformance_owner(group, capture)
            .map(|map| map.symbol)
            != Some(owner.symbol)
        {
            return Err(unserved("named member belongs to another implementation"));
        }
        let machine = self.required_machine(id, capture.instance, "captured instance")?;
        let Some([entry]) = self.typed.machine_states(machine).as_array() else {
            return Err(unserved("named capture without one actual entry"));
        };
        if !self.typed.instantiated_machine_state_matches(
            capture.instance,
            template,
            row.realization_state,
            entry.symbol,
        ) {
            return Err(unserved(
                "named capture changed its exact entry correspondence",
            ));
        }
        let expected = match call {
            StaticArgumentCall::Expression(_, written)
                if written.requirement_application.is_valid() =>
            {
                self.typed.applied_requirement_scope(
                    source.lexical_owner,
                    written.requirement_application,
                )
            }
            _ => group.conformance_application.trait_scope.scope(self.typed),
        }
        .and_then(|scope| scope.declaring_scope(self.typed, row.declaring_trait))
        .ok_or_else(|| unserved("named call lost its complete application"))?;
        let actual = self
            .typed
            .machine_conformance_requirement_scope(
                capture.instance,
                row.declaring_trait,
                row.requirement,
            )
            .map_err(unserved)?
            .ok_or_else(|| unserved("named capture lost its owning application"))?;
        if !actual.same_application(self.typed, &expected) {
            return Err(unserved(
                "named capture supplies another requirement application",
            ));
        }
        Ok(NamedCallTarget {
            body: NamedCallBody::Closed(capture.instance),
            member,
        })
    }

    /// A call is direct only when its authored selection, if recorded,
    /// resolved to exactly the called machine, and its call binding, if
    /// recorded, neither rebinds it nor reaches it through another
    /// declaration. All comparisons are of symbols.
    pub(in crate::read) fn direct_selection(
        &self,
        id: MachineId,
        target: SymbolHandle,
        selection: Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
        binding: Option<crate::declaration_selection::ResolvedAuthoredCallBinding>,
    ) -> Checked<()> {
        use crate::declaration_selection::AuthoredDeclarationSelectionTarget;
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        if !self.typed.symbols.symbols().nodes().is_valid(target) {
            return unserved("callee without a declaration symbol");
        }
        // Admit the selected declaration before interpreting the call's
        // qualifier. A retired data-owned target is invalid source, not an
        // unsupported receiver call. Requirements keep their separate owner.
        if self.typed.symbols.symbols().nodes().is_valid(target)
            && let Some(machine) = self.entered_machine(target)
        {
            self.declaration(id, machine)?;
        }
        // A closed callable targets its retained application while the author
        // still names the declaration. Requirements retain that correspondence
        // in their applied signature; body-bearing machines retain it in their
        // executable application. Neither is established by generated names.
        if selection.is_none()
            && binding.is_none()
            && self.typed.symbols.symbols().nodes().is_valid(target)
            && self.typed.symbols.get(target).kind == SymbolKind::MachineParameter
        {
            return unserved("static call has no authored selection");
        }
        let closed_requirement = self
            .typed
            .closed_requirement_application(target)
            .map(|application| application.template);
        let generated = match closed_requirement {
            Some(template) => Some(template),
            None => self
                .typed
                .executable_callable_template(target)
                .map_err(|what| refuse_at(id, Unserved::Call(what)))?,
        };
        let names_target = |symbol: SymbolHandle| {
            symbol == target
                || closed_requirement == Some(symbol)
                || self.instantiates_callable(target, symbol)
        };
        let selects_target = |symbol| {
            names_target(symbol)
                || self.entered_machine(symbol).is_some_and(|selected| {
                    self.entered_machine(target) == Some(selected)
                        // The retained application maps the execution entry
                        // to its exact template entry. The ledger can name
                        // that entry by its machine, as in a transition.
                        || generated.and_then(|template| self.entered_machine(template))
                            == Some(selected)
                })
        };
        if let Some(occurrence) = selection {
            let Some(selected) = self.typed.authored_declaration_selections().get(occurrence)
            else {
                return unserved("authored selection missing from its ledger");
            };
            match selected.target() {
                // The selection names the callee's machine or its one
                // entry state, and so does the call; a call of the machine
                // being read records the two differently.
                AuthoredDeclarationSelectionTarget::Resolved(resolved)
                    if selects_target(resolved.selected_symbol()) => {}
                AuthoredDeclarationSelectionTarget::Resolved(_) => {
                    return unserved("selection resolved to another declaration");
                }
                AuthoredDeclarationSelectionTarget::Intrinsic(_) => {
                    return unserved("intrinsic selection");
                }
                AuthoredDeclarationSelectionTarget::LateBound(_) => {
                    let mut refusal = refuse_at(id, Unserved::Call("late-bound selection"));
                    refusal.detail.push_str(&format!(
                        " for `{}`",
                        self.typed.symbols.display_path(target, "::")
                    ));
                    return Err(refusal);
                }
            }
        }
        match binding {
            None => Ok(()),
            Some(binding)
                if names_target(binding.selected) && binding.selected == binding.original =>
            {
                Ok(())
            }
            // Copying a lexical declaration rebinds the execution target,
            // while the authored binding keeps its original declaration.
            // The existing application/state correspondence must join them;
            // generated provenance alone is not that association.
            Some(binding)
                if self.instantiates_callable(target, binding.selected)
                    && self.instantiates_callable(binding.selected, binding.original) =>
            {
                Ok(())
            }
            Some(_) => unserved("rebound call"),
        }
    }

    /// A call the typed trees bound to no declaration is refused before
    /// anything asks what its target is: an unbound symbol has no kind,
    /// parent or generated origin to read. Typing leaves such a call unbound
    /// when the callee is chosen from a receiver's type or the name resolves
    /// to nothing.
    pub(in crate::read) fn bound_target(&self, id: MachineId, target: SymbolHandle) -> Checked<()> {
        if target.is_valid() && self.typed.symbols.symbols().nodes().is_valid(target) {
            return Ok(());
        }
        Err(refuse_at(id, Unserved::Call("without a bound target")))
    }

    fn read_call_mode(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: StaticArgumentCall<'_>,
        source: SourceOrigin,
        expected: Option<ValueType>,
    ) -> Checked<Option<Expression>> {
        // Both typed call nodes carry these fields. Their argument spans belong
        // to different tables and are opened only after validating the mode.
        macro_rules! dispatch {
            ($call:ident) => {
                (
                    $call.runtime_call,
                    $call.target_symbol,
                    &$call.machine_arguments,
                    $call.evidence_arguments.is_empty(),
                    $call.authored_machine_application.is_valid()
                        || $call.installed_interrupt_operation.is_some()
                        || $call.static_requirement_dispatch.is_some()
                        || $call.static_machine_parameter.is_valid(),
                )
            };
        }
        let (runtime, target, machine_arguments, no_evidence, static_dispatch) = match call {
            StaticArgumentCall::Statement(call) => dispatch!(call),
            StaticArgumentCall::Expression(_, call) => dispatch!(call),
        };
        let typed = self.typed;
        let arguments = || match call {
            StaticArgumentCall::Statement(call) => {
                typed.statement_table.expression_handles(call.arguments)
            }
            StaticArgumentCall::Expression(_, call) => {
                typed.expression_table.expression_handles(call.arguments)
            }
        };
        if let Some(runtime) = runtime {
            if target.is_valid() || !machine_arguments.is_empty() || !no_evidence || static_dispatch
            {
                return Err(refuse_at(
                    id,
                    Unserved::Call("runtime call with static dispatch or evidence"),
                ));
            }
            return self
                .runtime_call(id, slots, runtime, arguments(), source, expected)
                .map(Some);
        }
        self.bound_target(id, target)?;
        if no_evidence
            && !matches!(call, StaticArgumentCall::Expression(_, call) if call.receiver.is_valid())
        {
            return self.mathematical_application(
                id,
                slots,
                target,
                machine_arguments,
                arguments(),
                source,
            );
        }
        Ok(None)
    }

    pub(in crate::read) fn call_statement(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCall,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let mut read = self.read_call_statement(id, slots, call, source)?;
        crate::lower::operational::retain(&mut read, call.operational_acknowledgement, true);
        Ok(read)
    }

    fn read_call_statement(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCall,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        if let Some(read) =
            self.read_call_mode(id, slots, StaticArgumentCall::Statement(call), source, None)?
        {
            return Ok(read);
        }
        if let Some(dispatch) = &call.static_requirement_dispatch {
            return self.requirement_call(
                id,
                slots,
                StaticArgumentCall::Statement(call),
                dispatch,
                source,
            );
        }
        if call.reflected_field_origin.is_some() {
            return unserved("interrupt, requirement dispatch or reflected call");
        }
        let installed_interrupt = if let Some(request) = &call.installed_interrupt_operation {
            if !self.is_static_interrupt_install(call.target_symbol) {
                return unserved("installed interrupt operation");
            }
            if self.checking_generic_entry(id) && request.prepared.is_none() {
                None
            } else {
                Some(self.read_installed_interrupt(id, call.target_symbol, request)?)
            }
        } else {
            None
        };
        let (static_reach_binding, forwarded_binders, named) =
            match self.call_binding(id, slots, StaticArgumentCall::Statement(call), source)? {
                CallBinding::Generic(call) => return Ok(call),
                CallBinding::Closed {
                    reach,
                    forwarded,
                    named,
                } => (reach, forwarded, named),
            };
        // A boundary qualifier names a requirement without supplying a
        // receiver. An actual value outside the argument list is refused.
        let receiver = call.receiver_root_symbol.is_valid()
            || call.receiver_symbol.is_valid()
            || !call.receiver.is_empty();
        let qualified = named.is_some()
            || (call.receiver_root_symbol == call.receiver_symbol
                && call.receiver.len() == 1
                && self.names_requirement(call.target_symbol, call.receiver_symbol));
        if receiver && !qualified {
            return unserved("receiver call");
        }
        if !call.evidence_arguments.is_empty() {
            return unserved("evidence arguments");
        }
        let arguments = self
            .typed
            .statement_table
            .expression_handles(call.arguments);
        let slot = (call.receiver_root_symbol == call.receiver_symbol
            && call.receiver.len() == 1
            && self.names_requirement(call.target_symbol, call.receiver_symbol))
        .then_some(call.receiver_symbol);
        let mut read = if let Some(selected) = named {
            self.named_call(
                id,
                slots,
                selected,
                StaticArgumentCall::Statement(call),
                (arguments, source, None),
            )
        } else {
            self.call_selected_in_slot(
                id,
                slots,
                slot,
                call.target_symbol,
                arguments,
                source,
                None,
                static_reach_binding,
            )
        }?;
        if let Some(site) = installed_interrupt {
            let ExpressionKind::Call {
                callee:
                    CallTarget::Boundary {
                        installed_interrupt,
                        ..
                    },
                ..
            } = &mut read.kind
            else {
                return unserved("installed interrupt operation did not lower to a boundary call");
            };
            *installed_interrupt = Some(site);
        }
        let read = self.retain_static_reach(id, read, static_reach_binding)?;
        self.retain_forwarded_binders(id, read, forwarded_binders)
    }

    pub(in crate::read) fn call_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCallExpression,
        handle: ExpressionHandle,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let mut read = self.read_call_expression(id, slots, call, handle, source)?;
        crate::lower::operational::retain(&mut read, call.operational_acknowledgement, false);
        Ok(read)
    }

    fn read_call_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCallExpression,
        handle: ExpressionHandle,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        // Taken before anything nested is read, so no argument sees it.
        let expected = self.expected.take();
        // A layout query names no declaration; typing kept its operand.
        if let Some(query) = &call.layout_query {
            if matches!(
                query,
                crate::source_state::expression::DataLayoutQueryRequest::LocationAlignment
            ) {
                return self.storage_location(
                    id,
                    slots,
                    call,
                    source,
                    terminal_psi::StorageLocationQuery::Alignment,
                );
            }
            return self.layout_query(id, call, query, source);
        }
        if call.target_symbol.is_valid()
            && self
                .typed
                .symbols
                .builtin_function_for_symbol(call.target_symbol)
                == Some(symbols::BuiltinFunction::AddressOf)
            && !call.receiver.is_valid()
            && call.machine_arguments.is_empty()
            && call.evidence_arguments.is_empty()
        {
            return self.storage_location(
                id,
                slots,
                call,
                source,
                terminal_psi::StorageLocationQuery::Address,
            );
        }
        if let Some(assembly) = self.assembly_call_expression(id, slots, call, source)? {
            return Ok(assembly);
        }
        if !self.checking_generic_entry(id)
            && let Some(descriptor) =
                self.descriptor_control_call_expression(id, slots, call, source)?
        {
            return Ok(descriptor);
        }
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        if let Some(read) = self.read_call_mode(
            id,
            slots,
            StaticArgumentCall::Expression(handle, call),
            source,
            expected,
        )? {
            return Ok(read);
        }
        // The integer carrier query is answered only through its fields in a
        // static condition (`carriers`); its own body is no answer to run.
        if self.is_carrier_query(call) {
            return Err(refuse_at(
                id,
                Unserved::Call("integer carrier query read as a runtime value"),
            ));
        }
        if let Some(description) = self.declaration_query(id, call, expected, source)? {
            return Ok(description);
        }
        if let Some(reference) = self.borrow_factory_call(id, slots, call, source)? {
            return Ok(reference);
        }
        let installed_interrupt = if let Some(request) = &call.installed_interrupt_operation {
            if !self.is_static_interrupt_install(call.target_symbol) {
                return unserved("installed interrupt operation");
            }
            if self.checking_generic_entry(id) && request.prepared.is_none() {
                None
            } else {
                Some(self.read_installed_interrupt(id, call.target_symbol, request)?)
            }
        } else {
            None
        };
        if let Some(dispatch) = &call.static_requirement_dispatch {
            return self.requirement_call(
                id,
                slots,
                StaticArgumentCall::Expression(handle, call),
                dispatch,
                source,
            );
        }
        let (static_reach_binding, forwarded_binders, named) = match self.call_binding(
            id,
            slots,
            StaticArgumentCall::Expression(handle, call),
            source,
        )? {
            CallBinding::Generic(call) => return Ok(call),
            CallBinding::Closed {
                reach,
                forwarded,
                named,
            } => (reach, forwarded, named),
        };
        if let Some(operation) = &call.private_layout_operation {
            let symbols = &self.typed.symbols;
            if !symbols.symbols().nodes().is_valid(call.target_symbol)
                || symbols.sealed_intrinsic(symbols.get(call.target_symbol).parent)
                    != Some(
                        language_core::sealed_intrinsics::SealedIntrinsic::PrivateLayoutPlacement,
                    )
            {
                return unserved("private placement requires its sealed core machine");
            }
            if self.publication != terminal_codec::TerminalPublication::LayoutPolicyInvocation {
                let caller = self.machine_symbol(id)?;
                self.exact_toolchain_sources()
                    .map_err(str::to_owned)
                    .and_then(|sources| {
                        self.typed.check_private_callback_placement_owner(
                            &operation.selected_slot,
                            caller,
                            sources,
                        )
                    })
                    .map_err(|reason| {
                        let mut error = refuse_at(id, Unserved::Call("private callback placement"));
                        error.detail.push_str(": ");
                        error.detail.push_str(&reason);
                        error
                    })?;
            }
        }
        if let Some(request) = &call.quotient_operation {
            return self
                .quotient_operation_call(id, slots, handle, call, request, source, expected);
        }
        if call.layout_query.is_some() || call.native_code_layout.is_some() {
            return unserved("compiler operation call");
        }
        // Qualification names a declaration without supplying an extra
        // runtime argument. Typing owns that distinction for named operators
        // and machines; trait requirements retain their exact owner relation.
        let boundary_slot = if call.receiver.is_valid()
            && let ExpressionNode::Name(path) = self.node(id, call.receiver)?
            && self.names_requirement(call.target_symbol, path.symbol)
        {
            Some(path.symbol)
        } else {
            None
        };
        let qualified = named.is_some()
            || self.typed.call_has_no_runtime_receiver_for_target(call)
            || boundary_slot.is_some();
        let mut abstract_service = None;
        if call.requirement_application.is_valid() && named.is_none() {
            if !self
                .typed
                .expression_table
                .static_machine_application_is_valid(call.authored_machine_application)
            {
                return unserved("requirement call has no live supplying application");
            }
            let lexical_owner = self
                .typed
                .expression_table
                .static_machine_application(call.authored_machine_application)
                .lexical_owner;
            let scope = self
                .typed
                .applied_requirement_scope(lexical_owner, call.requirement_application)
                .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Call("requirement call lost its declaring application"),
                    )
                })?;
            if (self.rigid || self.alternative.is_some())
                && self.checking_generic_entry(id)
                && self
                    .typed
                    .closed_requirement_application(call.target_symbol)
                    .is_none()
                && !call.build_selection.is_valid()
            {
                self.visible_to(id, call.target_symbol)?;
                abstract_service =
                    Some(self.applied_service_requirement(id, call.target_symbol, &scope)?);
            } else if !self
                .typed
                .requirement_application_matches_contract_scope(call.target_symbol, &scope)
            {
                return unserved("requirement call selects another complete trait application");
            }
        }
        if (call.receiver.is_valid() && !qualified) || call.exact_coercion_target.is_valid() {
            return unserved("receiver, requirement or coercion call");
        }
        if !call.evidence_arguments.is_empty() {
            return unserved("evidence arguments");
        }
        let arguments = self
            .typed
            .expression_table
            .expression_handles(call.arguments);
        let mut read = if let Some(header) = abstract_service {
            self.call_of(
                id,
                slots,
                (header.into(), None),
                arguments,
                source,
                expected,
            )?
        } else if let Some(selected) = named {
            self.named_call(
                id,
                slots,
                selected,
                StaticArgumentCall::Expression(handle, call),
                (arguments, source, expected),
            )?
        } else {
            self.call_selected_in_slot(
                id,
                slots,
                boundary_slot,
                call.target_symbol,
                arguments,
                source,
                expected,
                static_reach_binding,
            )?
        };
        if let Some(site) = installed_interrupt {
            let ExpressionKind::Call {
                callee:
                    CallTarget::Boundary {
                        installed_interrupt,
                        ..
                    },
                ..
            } = &mut read.kind
            else {
                return unserved("installed interrupt operation did not lower to a boundary call");
            };
            *installed_interrupt = Some(site);
        }
        if call.build_selection.is_valid() {
            self.designate(id, call.build_selection, &mut read)?;
        }
        let read = self.retain_static_reach(id, read, static_reach_binding)?;
        self.retain_forwarded_binders(id, read, forwarded_binders)
    }

    /// A borrowed slice's location query selects its first live element.
    pub(in crate::read) fn alignment_view_element(
        &mut self,
        id: MachineId,
        record: semantic_vocabulary::StructuralTypeId,
    ) -> Checked<Option<semantic_vocabulary::StructuralTypeId>> {
        use crate::body::StorageShape;
        use semantic_vocabulary::ScalarType;
        use terminal_psi::ByteSequenceCarrier;
        Ok(match self.data_type(id, record)?.shape {
            StorageShape::ElementView { element, .. } => Some(element),
            StorageShape::ByteSequence(
                ByteSequenceCarrier::BorrowedView { .. } | ByteSequenceCarrier::BoundedView { .. },
            ) => {
                let byte = semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    8,
                )
                .expect("u8 is valid");
                Some(self.plain_scalar_storage(id, ScalarType::Integer(byte))?)
            }
            _ => None,
        })
    }

    /// Capture a live location once. Borrowed slices keep the first-element
    /// obligation even when no scalar value is loaded from the element.
    fn storage_location(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCallExpression,
        source: SourceOrigin,
        query: terminal_psi::StorageLocationQuery,
    ) -> Checked<Expression> {
        use semantic_vocabulary::ScalarType;
        use terminal_psi::StorageLocationQuery;
        let invalid = || {
            crate::reject(
                id,
                source,
                match query {
                    StorageLocationQuery::Address => {
                        "address_of needs an ordinary reference to addressable storage"
                    }
                    StorageLocationQuery::Alignment => {
                        "location alignment needs an accessible place, reference or nonempty borrowed slice"
                    }
                },
            )
        };
        let [operand] = self
            .typed
            .expression_table
            .expression_handles(call.arguments)
        else {
            return Err(invalid());
        };
        let mut place = self.expression(id, slots, *operand, None)?;
        // A borrowed formal is represented directly by its lent place. A named
        // or projected descriptor in value position already crosses Referent.
        let mut reference = match &place.kind {
            ExpressionKind::Slot(slot) => slots[*slot].borrowed.is_some(),
            ExpressionKind::Referent(_) => matches!(
                self.node(id, *operand)?,
                ExpressionNode::Name(_) | ExpressionNode::Member(_) | ExpressionNode::Indexed(_)
            ),
            _ => false,
        };
        let mut first_element = None;
        if let Some(ty @ ValueType::Record(record, _, _)) = place.result {
            if !reference && let Some((referent, _)) = self.reference_referent(id, ty)? {
                reference = true;
                place = Expression {
                    call_context: None,
                    source: place.source,
                    result: Some(referent),
                    kind: ExpressionKind::Referent(Box::new(place)),
                };
            } else if query == StorageLocationQuery::Alignment {
                first_element = self.alignment_view_element(id, record)?;
            }
        }
        if query == StorageLocationQuery::Address && !reference {
            return Err(invalid());
        }
        if first_element.is_none()
            && !matches!(place.kind, ExpressionKind::Referent(_))
            && !names_storage(&place)
        {
            return Err(invalid());
        }
        let home = match (&place.kind, place.result) {
            (ExpressionKind::Slot(slot), Some(value @ ValueType::Scalar(scalar, _)))
                if !slots[*slot].homed && slots[*slot].borrowed.is_none() =>
            {
                let plain = self.plain_scalar_reference(id, scalar)?;
                let reference = if let Some(policy) = value.policy() {
                    let carrier = self.typed.type_reference_symbol(plain);
                    self.typed
                        .type_reference_table
                        .find_arithmetic_result_type_reference(
                            carrier,
                            crate::body::Policy::domain(Some(policy)),
                        )
                        .ok_or_else(invalid)?
                } else {
                    plain
                };
                let storage = self.storage_type(id, reference, value)?;
                Some(self.data_type(id, storage)?.identity.clone())
            }
            _ => None,
        };
        let result = match query {
            StorageLocationQuery::Address => {
                semantic_vocabulary::IntegerType::supported_address_representation()
            }
            StorageLocationQuery::Alignment => semantic_vocabulary::IntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned,
                64,
            )
            .expect("u64 is valid"),
        };
        Ok(Expression {
            call_context: None,
            source,
            result: Some(ValueType::plain(ScalarType::Integer(result))),
            kind: ExpressionKind::StorageLocation {
                query,
                place: Box::new(place),
                home,
                first_element,
            },
        })
    }

    /// `size_of::<T>()` and `align_of::<T>()` (layouts/plans.md, "These forms
    /// take data types") measure the operand's existing physical storage.
    /// Records keep their selected layout; primitive carriers use their
    /// registered builtin storage. Forming a qualified type for this query
    /// establishes no value or permission. The selected target supplies the
    /// actual measurement.
    pub(in crate::read) fn layout_query(
        &mut self,
        id: MachineId,
        call: &TableCallExpression,
        query: &crate::source_state::expression::DataLayoutQueryRequest,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use language_core::data_layout_queries::DataLayoutQueryKind;
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let crate::source_state::expression::DataLayoutQueryRequest::Type { kind, operand } = query
        else {
            return unserved("alignment of a live storage location");
        };
        if !operand.type_reference.is_valid()
            || !call.arguments.is_empty()
            || !call.evidence_arguments.is_empty()
            || call.receiver.is_valid()
        {
            return unserved("layout query without exactly one type operand");
        }
        let value = self.value_type(id, operand.type_reference)?;
        let subject = match value {
            ValueType::Record(subject, _, _) => subject,
            ValueType::Scalar(..) => self.storage_type(id, operand.type_reference, value)?,
            ValueType::Rigid(_) => {
                return unserved("layout query with an unresolved storage carrier");
            }
        };
        let measurement = match kind {
            DataLayoutQueryKind::Size => terminal_psi::LayoutMeasurement::Size,
            DataLayoutQueryKind::Alignment => terminal_psi::LayoutMeasurement::Alignment,
        };
        let scalar_type = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .map_err(|_| refuse_at(id, Unserved::Call("u64 carrier")))?,
        );
        let application = self
            .scalar_applications
            .layout(subject, measurement, scalar_type)
            .map_err(|reason| refuse_at(id, Unserved::Call(reason)))?;
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::ScalarApplication { application },
            result: Some(ValueType::plain(scalar_type)),
            source,
        })
    }

    /// A sealed ordinary borrow returns the source's existing permission.
    /// Its closed result belongs to the actual application, never to the
    /// type a caller hopes to receive. Other interpretations still need
    /// their evaluated policy, content, profile and resident correspondence.
    fn borrow_factory_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use crate::source_state::expression::AccessBorrowBacking;
        use crate::source_state::types::TypeReferenceNode;

        let typed = self.typed;
        let Some(factory) = typed.access_borrow_factory(call.target_symbol).copied() else {
            return Ok(None);
        };
        let unavailable = |reason| refuse_at(id, Unserved::Call(reason));
        self.visible_to(id, factory.factory)?;
        self.direct_selection(
            id,
            call.target_symbol,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        let namespace = typed
            .expression_table
            .name_path_node(call.receiver)
            .map_or_else(SymbolHandle::invalid, |path| path.symbol);
        if (call.receiver.is_valid() && !self.names_requirement(call.target_symbol, namespace))
            || call.build_selection.is_valid()
            || call.static_requirement_dispatch.is_some()
            || call.requirement_application.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.static_machine_parameter.is_valid()
            || !call.evidence_arguments.is_empty()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.layout_query.is_some()
            || call.native_code_layout.is_some()
            || call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
        {
            return Err(unavailable(
                "sealed borrow has another call operation or value receiver",
            ));
        }
        let signature = typed
            .bodyless_callable_signature(call.authored_machine_application, call.target_symbol)
            .map_err(unavailable)?
            .ok_or_else(|| {
                unavailable("sealed borrow has no prepared closed declaration contract")
            })?;
        if !self.owns_call_arguments(
            id,
            call.authored_machine_application,
            factory.factory,
            &call.machine_arguments,
        ) {
            return Err(unavailable(
                "sealed borrow application belongs to another source call owner",
            ));
        }
        if !signature.type_parameters.is_empty()
            || !signature.conformance_bounds.is_empty()
            || !signature.invokes.is_empty()
            || signature.suspends
            || signature.blocks
            || signature.service_reach_is_installation_bound
            || signature.service_reach_row != crate::source_tables::ServiceReachRowTable::EMPTY_ROW
            || !signature.declares_no_crash_route
            || signature.termination_guarantee
                != source_declarations::TerminationGuarantee::NoGuarantee
            || !typed
                .service_reach_rows
                .services(signature.service_reach_row)
                .is_empty()
        {
            return Err(unavailable(
                "sealed borrow needs its complete static or operational contract",
            ));
        }
        let bound_type =
            |parameter| self.bound_type_argument(call.authored_machine_application, parameter);
        let source_type = bound_type(factory.source_parameter)
            .ok_or_else(|| unavailable("sealed borrow lost its exact source type argument"))?;
        let view_type = bound_type(factory.view_parameter)
            .ok_or_else(|| unavailable("sealed borrow lost its complete view type argument"))?;
        let Some([parameter]) = typed.state_signature_parameters(signature).as_array() else {
            return Err(unavailable(
                "sealed borrow closed declaration needs one source parameter",
            ));
        };
        let TypeReferenceNode::Reference {
            referee: declared_source,
            access: source_access,
            ..
        } = typed
            .type_reference_table
            .type_reference(parameter.type_reference)
        else {
            return Err(unavailable(
                "sealed borrow source parameter is not its declared reference",
            ));
        };
        let TypeReferenceNode::Reference {
            referee: declared_view,
            access: result_access,
            ..
        } = typed
            .type_reference_table
            .type_reference(signature.return_type)
        else {
            return Err(unavailable(
                "sealed borrow result is not its declared reference",
            ));
        };
        let same_index = |scope: &crate::source_state::SourceTypeScope, reference, bound| {
            scope
                .index_identity(typed, reference)
                .is_some_and(|identity| scope.index_identity(typed, bound) == Some(identity))
        };
        if !same_index(&self.source_scope, *declared_view, view_type)
            || *source_access != factory.access
            || *result_access != factory.access
            || parameter.is_const
            || parameter.relevance.is_erased()
            || parameter.is_mutable != (factory.access == ReferenceAccess::Mutable)
        {
            return Err(unavailable(
                "sealed borrow closed signature differs from its source and view binders",
            ));
        }
        let [argument] = typed.expression_table.expression_handles(call.arguments) else {
            return Err(unavailable(
                "sealed borrow needs exactly one actual source argument",
            ));
        };
        if let AccessBorrowBacking::Resident {
            placement_parameter,
            extent,
            granted,
            resident,
        } = factory.backing
        {
            let placement = bound_type(placement_parameter)
                .ok_or_else(|| unavailable("resident borrow lost its exact placement argument"))?;
            let (expected, false, Some(loan)) = self.formal(id, parameter)? else {
                return Err(unavailable(
                    "resident backing is not a borrowed source parameter",
                ));
            };
            let ValueType::Record(record, qualification, _) = expected else {
                return Err(unavailable(
                    "resident backing has no retained extent carrier",
                ));
            };
            let domains = qualification.domains;
            let instance = domains
                .members()
                .find(|domain| domain.declaration == resident);
            let Some([declared_placement, declared_schema]) = instance
                .and_then(|domain| typed.domain_arguments_for_instance(resident, domain.identity))
            else {
                return Err(unavailable(
                    "resident borrow lost its closed domain arguments",
                ));
            };
            let granted_instance = domains.members().find(|domain| {
                domain.declaration == granted
                    && typed
                        .domain_definition(granted)
                        .is_some_and(|definition| definition.semantic_id == domain.identity)
            });
            if self
                .record_sources
                .get(record)
                .map(|source| source.declaration)
                != Some(extent)
                || qualification.policy.is_some()
                || domains.members().count() != 2
                || granted_instance.is_none()
                || !same_index(&self.source_scope, *declared_placement, placement)
                || !same_index(&self.source_scope, *declared_schema, source_type)
            {
                return Err(unavailable(
                    "closed resident backing differs from its declared extent, placement or source schema",
                ));
            }

            // Establish the ordinary input loan, including its invariant type
            // arguments, before asking for evidence to interpret the content.
            let (actual, _) = self.lent(id, slots, *argument, &loan, expected)?;
            let carried = self.borrowed_argument_type(id, slots, &actual, expected, &loan)?;
            if !self.same_type(carried, expected) {
                return Err(self.mistyped(
                    id,
                    argument_source(&actual),
                    crate::read::rejections::Destination::Parameter,
                    Some(expected),
                    carried,
                    "resident loan and source parameter have different referent types",
                ));
            }
            // A layout may change the view's representation. Its qualification
            // must still include the domains of the original placement.
            let placement = self.resident_index(id, source, placement, source_type)?;
            let view_value = self.local_type(id, view_type)?;
            let mut view = self.effective_qualification(view_value);
            if let ValueType::Record(view_carrier, _, _) = view_value
                && let Some(access_view) = self.access_view_for_carrier(view_carrier)
                && let Some(domains) = view.domains.with(access_view.domain)
            {
                view.domains = domains;
            }
            if !placement.domains.is_subset_of(&view.domains) {
                return Err(crate::reject(
                    id,
                    source,
                    format!(
                        "the resident placement carries {}, but the requested view carries {}",
                        self.domains_named(placement),
                        self.domains_named(view),
                    ),
                ));
            }
            let ValueType::Record(view_carrier, _, _) = view_value else {
                return Err(unavailable(
                    "resident view needs evaluated layout, content, profile and policy custody",
                ));
            };
            let Some(access_view) = self.access_view_for_carrier(view_carrier).cloned() else {
                return Err(unavailable(
                    "resident view needs evaluated layout, content, profile and policy custody",
                ));
            };
            let source_value = self.local_type(id, source_type)?;
            let ValueType::Record(source_record, _, _) = source_value else {
                return Err(unavailable("resident source schema is not a record"));
            };
            if access_view.schema != source_record {
                return Err(unavailable(
                    "resident view schema disagrees with the resident content schema",
                ));
            }
            let (base_field, length_field) = self.extent_geometry_fields(id, record)?;
            let granted_domain = granted_instance.expect("checked above");
            let resident_domain = instance.expect("checked above");
            let ExpressionKind::Borrow { place, .. } = actual.kind else {
                return Err(unavailable("resident loan is not a direct place borrow"));
            };
            let result = self.local_type(id, signature.return_type)?;
            let regions = self.formed_loan_regions(id, slots, &place)?;
            let result = crate::read::places::with_regions(result, regions);
            return Ok(Some(Expression {
                call_context: None,
                result: Some(result),
                kind: ExpressionKind::EstablishAccessReference {
                    access: factory.access,
                    place,
                    resident: Some(crate::body::ReadResidentReference {
                        extent_carrier: record,
                        base: base_field,
                        length: length_field,
                        granted: granted_domain,
                        resident: resident_domain,
                    }),
                },
                source,
            }));
        }
        // Ordinary identity views can return a loan only when no remaining
        // contract needs evidence. A resident argument mismatch is an error
        // even when the closed header also has predicate obligations.
        if !signature.contracts.is_empty() {
            return Err(unavailable(
                "sealed borrow needs its complete static or operational contract",
            ));
        }
        if !same_index(&self.source_scope, *declared_source, source_type) {
            return Err(unavailable(
                "sealed borrow closed source differs from its source binder",
            ));
        }
        let source_value = self.local_type(id, source_type)?;
        let view_value = self.local_type(id, view_type)?;
        if let ValueType::Record(view_carrier, view_qual, _) = view_value
            && let Some(access_view) = self.access_view_for_carrier(view_carrier).cloned()
            && let ValueType::Record(source_record, source_qual, _) = source_value
            && access_view.schema == source_record
            && view_qual == Qualification::NONE
            && source_qual == Qualification::NONE
        {
            let (expected, false, Some(loan)) = self.formal(id, parameter)? else {
                return Err(unavailable(
                    "placed RAM borrow is not a borrowed source parameter",
                ));
            };
            let (actual, _) = self.lent(id, slots, *argument, &loan, expected)?;
            let ExpressionKind::Borrow { place, .. } = actual.kind else {
                return Err(unavailable("placed RAM loan is not a direct place borrow"));
            };
            let result = self.local_type(id, signature.return_type)?;
            let regions = self.formed_loan_regions(id, slots, &place)?;
            let result = crate::read::places::with_regions(result, regions);
            return Ok(Some(Expression {
                call_context: None,
                result: Some(result),
                kind: ExpressionKind::EstablishAccessReference {
                    access: factory.access,
                    place,
                    resident: None,
                },
                source,
            }));
        }
        if !self.same_type(Some(source_value), view_value) {
            return Err(unavailable(
                "a different qualified view needs evaluated policy, layout and backing correspondence",
            ));
        }
        let result = self.local_type(id, signature.return_type)?;
        Ok(Some(
            self.borrow_value(id, slots, *argument, result, source)?,
        ))
    }

    /// Attaches a Build selection's designated operands to the call typing
    /// spelled for it. scoped_execution.md: the operations "themselves run
    /// as admitted Build operations. No product receiver, function body,
    /// initializer, or provider is executed." So the call stays the
    /// ordinary boundary call it is, and the reference to the declarations
    /// it names rides beside it to the operation lowering emits.
    ///
    /// Only an operation of the toolchain's own selection protocol receives
    /// one: the Build host hands the reference to no other callee. Companion
    /// production then authenticates each request's complete application and
    /// physical argument shape against the accepted boundary declaration.
    fn designate(
        &mut self,
        id: MachineId,
        selection: arena::Handle<crate::source_state::expression::BuildSelectionCall>,
        read: &mut Expression,
    ) -> Checked<()> {
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let Some(request) = self
            .typed
            .expression_table
            .build_selection_request(selection)
        else {
            return unserved("Build selection without its designated operands");
        };
        let ExpressionKind::Call {
            callee: CallTarget::Boundary { boundary, .. },
            ..
        } = &read.kind
        else {
            return unserved("Build selection on a call that is no boundary operation");
        };
        let protocol = self
            .boundaries
            .row(*boundary)
            .and_then(|row| self.typed.trait_machine_signature(row.source))
            .is_some_and(|(owner, _)| {
                crate::source_symbols::is_build_protocol(
                    &self.typed.symbols,
                    owner.symbol,
                    language_core::build_protocol::SELECTION_PROTOCOL,
                )
            });
        if !protocol {
            return unserved("Build selection outside the toolchain's selection protocol");
        }
        // Provider readiness names a boundary trait application. Its host
        // row states that application and the boundaries it covers, so the
        // application is retained as the same service row a call of one of
        // its requirements uses (provider_selection.md, "Build provider
        // readiness"). The route declares boundaries only of traits with no
        // parameters (`boundary`), so an applied requirement stays refused.
        let readiness = match request {
            BuildSelectionRequest::ProviderReadiness(readiness) => Some(readiness.requirement),
            BuildSelectionRequest::Service { requirement, .. } => Some(*requirement),
            BuildSelectionRequest::Entry(_)
            | BuildSelectionRequest::Declaration(_)
            | BuildSelectionRequest::Exclusion(_) => None,
        };
        let readiness = match readiness {
            Some(requirement) => {
                let typed = self.typed;
                let lexical_owner = self.machine_symbol(id)?;
                let scope = typed
                    .build_provider_requirement_scope(requirement, lexical_owner)
                    .map_err(|reason| refuse_at(id, Unserved::Call(reason)))?;
                if matches!(request, BuildSelectionRequest::ProviderReadiness(_))
                    && (!typed.trait_type_parameters(scope.declaration).is_empty()
                        || !scope.declaration.lifetime_parameters.is_empty())
                {
                    return Err(refuse_at(
                        id,
                        Unserved::Call(
                            "Build provider readiness for a requirement applied to arguments",
                        ),
                    ));
                }
                let service = self.service(id, scope)?;
                self.awaits(service);
                Some(service)
            }
            None => None,
        };
        let ExpressionKind::Call { designated, .. } = &mut read.kind else {
            return Err(refuse_at(
                id,
                Unserved::Call("Build selection on a call that is no boundary operation"),
            ));
        };
        *designated = Some(crate::body::DesignatedOperands {
            request: selection,
            selecting: id,
            readiness,
        });
        Ok(())
    }

    /// A call through an implementation parameter, `Selected::apply(x)`.
    /// The typed trees record the parameter, the requirement and, once a
    /// static application closed the parameter, the member that realizes
    /// it, each as a symbol.
    ///
    /// In a machine stage 04 generated for an application the call targets
    /// that member and is the direct call of it (generics.md: "Each
    /// invocation of a static callable argument becomes a direct selected
    /// call after specialization"). The selection is recorded so a checker
    /// can join this machine to its generic body.
    fn requirement_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: StaticArgumentCall<'_>,
        dispatch: &crate::source_state::StaticRequirementDispatch,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let (unsupported, target, application_handle, raw_arguments, arguments, binding) =
            match call {
                StaticArgumentCall::Expression(_, call) => (
                    call.runtime_call.is_some()
                        || call.build_selection.is_valid()
                        || call.quotient_operation.is_some()
                        || call.private_layout_operation.is_some()
                        || call.layout_query.is_some()
                        || call.native_code_layout.is_some()
                        || call.installed_interrupt_operation.is_some()
                        || call.receiver.is_valid()
                        || call.requirement_application.is_valid()
                        || call.exact_coercion_target.is_valid()
                        || call.static_machine_parameter.is_valid()
                        || !call.evidence_arguments.is_empty(),
                    call.target_symbol,
                    call.authored_machine_application,
                    call.machine_arguments.as_ref(),
                    self.typed
                        .expression_table
                        .expression_handles(call.arguments),
                    call.authored_call_binding,
                ),
                StaticArgumentCall::Statement(call) => (
                    call.installed_interrupt_operation.is_some()
                        || call.reflected_field_origin.is_some()
                        || call.receiver_root_symbol.is_valid()
                        || call.receiver_symbol.is_valid()
                        || !call.receiver.is_empty()
                        || call.static_machine_parameter.is_valid()
                        || !call.evidence_arguments.is_empty(),
                    call.target_symbol,
                    call.authored_machine_application,
                    call.machine_arguments.as_ref(),
                    self.typed
                        .statement_table
                        .expression_handles(call.arguments),
                    None,
                ),
            };
        if unsupported {
            return unserved("requirement dispatch with another call feature");
        }
        if !dispatch.requirement.is_valid() {
            return unserved("requirement dispatch with no requirement");
        }
        // The member's value parameters, bound by this call's static
        // arguments (`Implementation::value::<7>(x)`).
        let declared =
            self.declared_requirement(id, dispatch.declaring_trait, dispatch.requirement)?;
        let binders = self.requirement_binders(id, declared)?;
        let value_arguments = self.static_value_arguments(
            id,
            &binders,
            dispatch.realization_machine,
            application_handle,
            raw_arguments,
            false,
        )?;
        if !dispatch.evidence_parameter.is_valid() {
            return unserved("static requirement dispatch");
        }
        // An evidence parameter keeps its exact authored child. A named map
        // is authenticated by the same retained application and contract scope.
        if dispatch.evidence_parameter.is_valid() {
            let original = call.registration_operation(self.typed);
            if !self.typed.symbols.symbols().nodes().is_valid(original) {
                return unserved("requirement dispatch lost its original source operation");
            }
            let declared = self
                .typed
                .evidence_requirement_declaration(original)
                .map_err(|reason| {
                    let mut refusal =
                        refuse_at(id, Unserved::Call("implementation parameter requirement"));
                    refusal.detail.push_str(": ");
                    refusal.detail.push_str(&reason);
                    refusal
                })?;
            if self.typed.symbols.get(original).parent != dispatch.evidence_parameter
                || declared.is_none_or(|required| required.symbol != dispatch.requirement)
                || binding.is_some_and(|binding| {
                    binding.selected != binding.original || binding.original != original
                })
            {
                return unserved(
                    "requirement dispatch not bound to its exact parameter requirement",
                );
            }
        }
        if !dispatch.realization_machine.is_valid() {
            return unserved("requirement dispatch with no realization");
        }
        // The call targets the member that realizes the requirement, or,
        // when the call binds value parameters, the machine stage 04
        // generated from that member for them.
        let target = if dispatch.realization_state == target {
            dispatch.realization_machine
        } else if !value_arguments.is_empty()
            && self
                .typed
                .executable_callable_template(target)
                .map_err(|what| refuse_at(id, Unserved::Call(what)))?
                == Some(dispatch.realization_state)
        {
            target
        } else {
            return unserved("requirement dispatch that targets another machine");
        };
        let caller = call.lexical_owner(self.typed);
        if !self.typed.symbols.symbols().nodes().is_valid(caller) {
            return unserved("selected call lost its actual static argument owner");
        }
        let (operand, operand_owner) = self
            .typed
            .selected_implementation_operand(caller, dispatch.evidence_parameter)
            .map_err(|reason| refuse_at(id, Unserved::Call(reason)))?;
        let operand = operand.clone();
        let required_source = self
            .typed
            .source_call_requirement_signature(caller, call)
            .map_err(|reason| {
                let mut refusal = refuse_at(id, Unserved::Call("applied public requirement"));
                refusal.detail.push_str(": ");
                refusal.detail.push_str(&reason);
                refusal
            })?;
        let machine = self.call_target_symbol(id, target)?;
        let callee = self.machine(machine)?;
        self.selected_call(
            id,
            slots,
            (
                callee,
                dispatch.clone(),
                operand,
                operand_owner,
                value_arguments,
                None,
            ),
            required_source,
            (arguments, source, None),
        )
    }

    /// All selected calls use the same public-header, argument and emission
    /// path. The selection describes the choice; normal refinement checking
    /// still owes the body's contract independently.
    fn selected_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        selection: (
            MachineId,
            crate::source_state::StaticRequirementDispatch,
            crate::source_state::expression::StaticMachineArgument,
            SymbolHandle,
            Vec<semantic_vocabulary::ScalarTerm>,
            Option<terminal_check_tables::program::SelectedStaticRecordOperand>,
        ),
        required_source: &'t crate::source_state::signature::StateSignature,
        (arguments, source, expected): (&[ExpressionHandle], SourceOrigin, Option<ValueType>),
    ) -> Checked<Expression> {
        let (callee, dispatch, operand, operand_owner, value_arguments, static_record) = selection;
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let machine = self.machine_symbol(callee)?;
        // The requirement's clauses name rows of the selected body's
        // implementation, such as the `equals` a law is about.
        let implementation = self.typed.owned_conformance_realization(machine);
        let conformance = implementation.map(|(conformance, _)| conformance.symbol);
        let evidence_comparison = implementation.is_some_and(|(conformance, row)| {
            use language_core::sealed_intrinsics::SealedIntrinsic::{
                EqualityEvidence, EqualityProtocol,
            };
            self.typed
                .symbols
                .sealed_intrinsic(conformance.trait_symbol)
                == Some(EqualityEvidence)
                && self.typed.symbols.sealed_intrinsic(row.declaring_trait)
                    == Some(EqualityProtocol)
        });
        let outer = std::mem::replace(&mut self.witness_conformance, conformance);
        let required = self.requirement_signature(
            id,
            required_source,
            if required_source.type_parameters.is_empty() {
                &[]
            } else {
                &value_arguments
            },
        );
        self.witness_conformance = outer;
        let (mut required, _) = required?;
        if evidence_comparison {
            required.termination = crate::body::Termination::Promised;
            required.reaches = crate::Ceiling::Authored(Vec::new());
            required.crashes = crate::body::CrashCeiling::DeclaredNone;
        }
        let supplied = self
            .signatures
            .get(callee)
            .cloned()
            .ok_or_else(|| refuse_at(id, Unserved::Call("selected body has no signature")))?;
        if !self.same_signature(id, &required, &supplied, machine)? {
            return unserved("selected body has another runtime signature");
        }
        if !self.typed.symbols.symbols().nodes().is_valid(operand_owner) {
            return unserved("selected call lost its actual operand supplier");
        }
        let Some(operand_identity) = self
            .typed
            .declared_static_operand_identity(
                crate::source_state::type_identity::DeclaredStaticOperandIdentityRequest {
                    operand:
                        crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                            &operand,
                        ),
                    lexical_owner: operand_owner,
                    binders: &[],
                    lifetime_binders: &[],
                    exact_toolchain_sources: self
                        .shared
                        .exact_toolchain_sources(self.typed)
                        .map_err(|reason| crate::read::unavailable(id, reason))?,
                },
            )
            .and_then(|identity| self.typed.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
        else {
            return unserved("selected call lost its complete implementation operand identity");
        };
        let mut envelope = self.signature_envelope(id, required_source)?;
        if evidence_comparison {
            // The equality evidence bound promises its inherited comparison is
            // total. Carry that guarantee into the selected public call header.
            envelope.termination = terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            };
        }
        let required_contract = self.declarations.push(crate::read::DeclarationContract {
            signature: required,
            source: required_source,
            envelope,
            selection: Some(crate::read::DeclarationSelection {
                caller: id,
                body: callee,
                dispatch: dispatch.clone(),
                operand,
                owner: operand_owner,
            }),
        });
        let read = self.call_of(
            id,
            slots,
            (callee.into(), Some(required_contract)),
            arguments,
            source,
            expected,
        )?;
        self.selections.push(crate::Selected {
            caller: id,
            required_contract: Some(required_contract),
            source_operand: Some(terminal_check_tables::program::SelectedSourceOperand {
                identity: operand_identity,
                supplier: operand_owner,
                static_record,
            }),
            parameter: dispatch.evidence_parameter,
            declaring_trait: dispatch.declaring_trait,
            requirement: dispatch.requirement,
            implementation: callee,
            value_arguments,
        });
        Ok(read)
    }

    /// Close the authenticated named row through the same selected-call path.
    /// Its public contract does not make the body directly callable.
    fn named_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: NamedCallTarget<'t>,
        call: StaticArgumentCall<'_>,
        (arguments, source, expected): (&[ExpressionHandle], SourceOrigin, Option<ValueType>),
    ) -> Checked<Expression> {
        let NamedCallTarget { body, member } = target;
        let ConformanceCallMember {
            implementation: owner,
            row,
            signature: required,
        } = member;
        let body = match body {
            NamedCallBody::Closed(symbol) => symbol,
            NamedCallBody::SymbolicMap(map_arguments) => {
                // Read the selected member under its public entry, with the exact
                // map arguments supplied by this caller.
                let outer = self.signature_view_owner.replace(row.realization_machine);
                let callee = self.application(
                    id,
                    row.realization_machine,
                    ApplicationTypes::SelectedMap(map_arguments),
                );
                self.signature_view_owner = outer;
                return self.call_of(
                    id,
                    slots,
                    (callee?.into(), None),
                    arguments,
                    source,
                    expected,
                );
            }
        };
        let machine = self.required_machine(id, body, "named call target")?;
        let Some([entry]) = self.typed.machine_states(machine).as_array() else {
            return Err(refuse_at(
                id,
                Unserved::Call("named call lost its actual entry"),
            ));
        };
        let dispatch = crate::source_state::StaticRequirementDispatch {
            evidence_parameter: SymbolHandle::invalid(),
            declaring_trait: row.declaring_trait,
            requirement: row.requirement,
            realization_machine: body,
            realization_state: entry.symbol,
        };
        let lexical_owner = self.machine_symbol(id)?;
        let (operand, supplier) = self
            .typed
            .source_call_selected_operand(lexical_owner, call)
            .map_err(|reason| {
                let mut error = refuse_at(
                    id,
                    Unserved::Call("named call lost its retained source operand"),
                );
                error.detail.push_str(": ");
                error.detail.push_str(&reason);
                error
            })?;
        if operand.symbol != owner.symbol {
            return Err(refuse_at(
                id,
                Unserved::Call("named call selected another source implementation"),
            ));
        }
        let mut operand = operand.into_owned();
        let mut supplier = supplier;
        let static_record = if let Some((actual, actual_supplier, binding)) =
            self.selected_record_operand(id, call, &operand, supplier)?
        {
            operand = actual;
            supplier = actual_supplier;
            Some(binding)
        } else {
            None
        };
        let callee = self.machine(body)?;
        self.selected_call(
            id,
            slots,
            (
                callee,
                dispatch,
                operand,
                supplier,
                Vec::new(),
                static_record,
            ),
            required,
            (arguments, source, expected),
        )
    }

    /// Read exact retained value bindings through the ordinary scalar owner.
    /// Declaration order determines the tuple; each binder must occur once.
    pub(in crate::read) fn bound_scalar_values(
        &self,
        id: MachineId,
        binders: &[(SymbolHandle, semantic_vocabulary::ScalarType)],
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) -> Checked<Vec<semantic_vocabulary::ScalarTerm>> {
        self.bound_scalar_values_in_scope(id, binders, application, false)
    }

    fn bound_scalar_values_in_scope(
        &self,
        id: MachineId,
        binders: &[(SymbolHandle, semantic_vocabulary::ScalarType)],
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        rigid: bool,
    ) -> Checked<Vec<semantic_vocabulary::ScalarTerm>> {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        let unserved = |what| refuse_at(id, Unserved::Call(what));
        let bindings = self
            .typed
            .expression_table
            .static_machine_application_bindings(application);
        if bindings.len() != binders.len() {
            return Err(unserved(
                "value application has an incomplete binding tuple",
            ));
        }
        let mut ordered = bindings.iter().collect::<Vec<_>>();
        ordered.sort_unstable_by_key(|binding| {
            (
                binding.parameter.arena_index(),
                binding.parameter.generation(),
            )
        });
        if ordered
            .windows(2)
            .any(|pair| pair[0].parameter == pair[1].parameter)
        {
            return Err(unserved("value application repeats a binder"));
        }
        let mut values = Vec::with_capacity(binders.len());
        for &(parameter, scalar_type) in binders {
            let Ok(position) = ordered.binary_search_by_key(
                &(parameter.arena_index(), parameter.generation()),
                |binding| {
                    (
                        binding.parameter.arena_index(),
                        binding.parameter.generation(),
                    )
                },
            ) else {
                return Err(unserved("value parameter has no unique retained binding"));
            };
            let binding = ordered[position];
            let StaticMachineBindingValue::Const(reference) = binding.value else {
                return Err(unserved("value parameter is not bound to a static value"));
            };
            values.push(self.bound_scalar_value(id, scalar_type, reference, rigid)?);
        }
        Ok(values)
    }

    /// One canonical scalar Const leaf, shared by scalar-only and mixed schema applications.
    /// The value is written as a type reference's operand, or as the static
    /// operand itself where a call keeps only that (a definition's binder);
    /// with `rigid`, one of the reading machine's own binders stands for its
    /// input.
    pub(in crate::read) fn bound_scalar_value<'a>(
        &self,
        id: MachineId,
        scalar_type: semantic_vocabulary::ScalarType,
        written: impl Into<StaticValue<'a>>,
        rigid: bool,
    ) -> Checked<semantic_vocabulary::ScalarTerm> {
        use crate::source_state::types::PrimitiveType;
        use semantic_vocabulary::{ScalarTerm, ScalarType};
        let unserved = |what| refuse_at(id, Unserved::Call(what));
        let (symbol, operand) = match written.into() {
            StaticValue::Reference(reference) => {
                if !self
                    .typed
                    .type_reference_table
                    .contains_type_reference(reference)
                {
                    return Err(unserved("static value lost its retained type reference"));
                }
                let symbol = match self.typed.type_reference_table.type_reference(reference) {
                    crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => *symbol,
                    _ => SymbolHandle::invalid(),
                };
                let operand = self
                    .typed
                    .static_operand_from_type_reference(reference)
                    .map_err(unserved)?;
                (symbol, std::borrow::Cow::Owned(operand))
            }
            StaticValue::Operand(operand) => (operand.symbol, std::borrow::Cow::Borrowed(operand)),
        };
        if rigid
            && symbol.is_valid()
            && let Some(input) = self.const_scope.iter().find(|input| {
                input.symbol == symbol && input.owner == id && input.scalar_type == scalar_type
            })
        {
            return Ok(ScalarTerm::value(input.value, scalar_type));
        }
        let primitive = match scalar_type {
            ScalarType::Integer(carrier) if !carrier.is_address() => {
                let fixed = carrier
                    .bits()
                    .and_then(|bits| {
                        numerics::integer_carrier::FixedInteger::new(
                            carrier.sign(),
                            u64::from(bits),
                        )
                    })
                    .ok_or_else(|| unserved("static value has an unresolved integer carrier"))?;
                PrimitiveType::Integer(fixed)
            }
            ScalarType::Boolean => PrimitiveType::Bool,
            _ => {
                return Err(unserved(
                    "value parameter has an unsupported scalar carrier",
                ));
            }
        };
        let value = self
            .typed
            .prepare_callable_scalar_argument(primitive, &operand)
            .map_err(unserved)?;
        Ok(match value {
            ExpressionNode::Integer(literal) => {
                let (value, scalar_type) = self.literal(id, &literal, Some(scalar_type))?;
                ScalarTerm::Integer { scalar_type, value }
            }
            ExpressionNode::Boolean(value) => ScalarTerm::Boolean(value),
            _ => return Err(unserved("static value did not retain its scalar meaning")),
        })
    }

    /// The canonical values a call binds the requirement's parameters to.
    /// The retained declaration supplies its exact binder association;
    /// the authored list remains checked against that same application.
    /// With no value parameter the call may carry no static argument.
    fn static_value_arguments(
        &self,
        id: MachineId,
        binders: &[(SymbolHandle, semantic_vocabulary::ScalarType)],
        declaration: SymbolHandle,
        application_handle: crate::source_state::static_applications::StaticMachineApplicationHandle,
        authored_arguments: &[crate::source_state::expression::StaticMachineArgument],
        rigid: bool,
    ) -> Checked<Vec<semantic_vocabulary::ScalarTerm>> {
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let table = &self.typed.expression_table;
        if application_handle.is_valid()
            && !table.static_machine_application_is_valid(application_handle)
        {
            return unserved("requirement call with a stale method application");
        }
        let (application, arguments, bindings) = if application_handle.is_valid() {
            (
                Some(table.static_machine_application(application_handle)),
                table.static_machine_application_arguments(application_handle),
                table.static_machine_application_bindings(application_handle),
            )
        } else {
            (None, &[][..], &[][..])
        };
        if let Some(application) = application
            && (!application.selected_machine_arguments.is_empty()
                || !application.input_selections.is_empty()
                || !application.lifetime_bindings.is_empty()
                || application.conformance_selection.is_some()
                || application.callable_contract_source.is_valid())
        {
            return unserved("requirement call with a static application feature");
        }
        // The call's own list, when it keeps one, is the application's.
        if !authored_arguments.is_empty() && authored_arguments != arguments {
            return unserved("requirement call whose static arguments differ from its application");
        }
        if binders.is_empty()
            && self
                .typed
                .closed_requirement_application(declaration)
                .is_some()
        {
            self.typed
                .require_closed_requirement_call_application(declaration, application_handle)
                .map_err(|reason| refuse_at(id, Unserved::Call(reason)))?;
            return Ok(Vec::new());
        }
        if arguments.len() != binders.len() || bindings.len() != binders.len() {
            return unserved("requirement call with static arguments");
        }
        if binders.is_empty() {
            return Ok(Vec::new());
        }
        if application.is_none_or(|application| application.binding_declaration != declaration) {
            return unserved("requirement call binds another declaration");
        }
        let parameters = if let Some(machine) = self.typed.machine_by_symbol(declaration) {
            self.typed.machine_callable_parameters(machine)
        } else if let Some((_, requirement)) = self.typed.trait_machine_signature(declaration) {
            self.typed
                .state_signature_type_parameters(requirement)
                .to_vec()
        } else {
            return unserved("requirement call lost its binding declaration");
        };
        let binders = self.value_binder_correspondence(id, binders, (&parameters).into())?;
        self.bound_scalar_values_in_scope(id, &binders, application_handle, rigid)
    }

    /// Generic calls retain one complete application. Each binder contributes
    /// its own type or value input without choosing a separate tuple-shaped path.
    fn generic_application_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &StaticInvocation<'_>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use crate::source_state::data::TypeParameterKind;

        let boundary = self
            .typed
            .trait_machine_signature(call.target)
            .filter(|(owner, method)| owner.is_boundary && !method.type_parameters.is_empty());
        let (target, has_extra_features) = if let Some((owner, method)) = boundary {
            // An applied owner needs its complete service identity, in addition
            // to the method's own static arguments.
            if !owner.type_parameters.is_empty()
                || !owner.lifetime_parameters.is_empty()
                || self
                    .typed
                    .state_signature_type_parameters(method)
                    .iter()
                    .any(|parameter| {
                        !matches!(
                            parameter.kind,
                            TypeParameterKind::Type
                                | TypeParameterKind::Const { .. }
                                | TypeParameterKind::Value { .. }
                                | TypeParameterKind::Machine { .. }
                        )
                    })
            {
                return Ok(None);
            }
            (
                method.symbol,
                call.runtime_receiver && call.receiver != Some(owner.symbol),
            )
        } else {
            let Some(target) = self.entered_machine(call.target) else {
                return Ok(None);
            };
            let Some(machine) = self.typed.machine_by_symbol(target) else {
                return Ok(None);
            };
            let parameters = self.typed.machine_type_parameters(machine);
            if parameters.is_empty()
                || parameters.iter().any(|parameter| {
                    !matches!(
                        parameter.kind,
                        TypeParameterKind::Type
                            | TypeParameterKind::Const { .. }
                            | TypeParameterKind::Value { .. }
                            | TypeParameterKind::Machine { .. }
                            | TypeParameterKind::Proof { .. }
                    )
                })
            {
                return Ok(None);
            }
            (
                target,
                (call.runtime_receiver
                    && !call
                        .receiver
                        .is_some_and(|qualifier| self.names_boundary_carrier(target, qualifier)))
                    || !machine.conformance_bounds.is_empty(),
            )
        };
        if call.unsupported || has_extra_features {
            return Err(refuse_at(
                id,
                Unserved::Call("generic application with another call feature"),
            ));
        }
        self.direct_selection(id, call.target, call.selection, call.binding)?;
        let caller = self.machine_symbol(id)?;
        if target == caller
            && self.mathematical
            && self
                .typed
                .machine_by_symbol(target)
                .is_some_and(|machine| self.named_law_clause(machine).is_some())
        {
            // A recursive citation at the same universe and carrier tuple
            // uses the open theorem. These binders have no scalar operands.
            let prepared = self.application_bindings(
                id,
                caller,
                target,
                call.application,
                call.authored_arguments,
            )?;
            let typed = self.typed;
            let exact = |reference| {
                typed
                    .static_operand_from_type_reference(reference)
                    .ok()
                    .filter(|value| value.is_bare_declaration())
                    .map(|value| value.symbol)
            };
            use crate::source_state::static_applications::StaticMachineBindingValue as Binding;
            if !prepared.parameters.iter().all(|parameter| {
                prepared
                    .bindings
                    .get(&parameter.symbol)
                    .is_some_and(|binding| match binding.value {
                        Binding::Type(reference) | Binding::Const(reference) => {
                            exact(reference) == Some(parameter.symbol)
                        }
                        Binding::RuntimeValue { subject, .. } => subject == parameter.symbol,
                        _ => false,
                    })
            }) {
                return Err(refuse_at(
                    id,
                    Unserved::Call(
                        "recursive theorem citation changes its universe or carrier arguments",
                    ),
                ));
            }
            return self
                .call_of(id, slots, (id.into(), None), call.arguments, source, None)
                .map(Some);
        }
        let arguments = self.application_arguments(
            id,
            caller,
            target,
            call.application,
            call.authored_arguments,
        )?;
        let callee = if let Some((owner, requirement)) = boundary {
            self.require_ordinary_boundary_call(id, requirement.symbol)?;
            self.visible_to(id, target)?;
            self.declared_service(id, owner)?;
            self.require_closed_callable(id, requirement, "boundary requirement")?;
            if crate::source_state::boundary_completions::boundary_requirement_completion(
                self.typed, target,
            ) != semantic_vocabulary::BoundaryCompletion::NormalReturn
            {
                return Err(refuse_at(
                    id,
                    Unserved::Call("generic boundary call with a terminal completion"),
                ));
            }
            // Only the generic source check calls this rigid header. Closed
            // applications still dispatch through their selected boundary.
            self.applied_requirement(id, requirement, arguments.types, arguments.type_sources)?
        } else if self
            .typed
            .sealed_callable(target)
            .is_some_and(|intrinsic| intrinsic.specializes_bodyless_header())
            || matches!(
                self.typed.core_vocabulary(target),
                Some(
                    language_core::core_vocabulary::CoreVocabulary::TaskRegister(_)
                        | language_core::core_vocabulary::CoreVocabulary::SegmentSelector(_)
                )
            )
        {
            self.visible_to(id, target)?;
            // The generic caller proves the primitive's declared contract at
            // its own type arguments. The closed call names the checked boundary.
            let (_, header) = self
                .typed
                .bodyless_machine_signature(target)
                .map_err(|reason| crate::read::unavailable(id, reason))?
                .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Call("compiler operation lost its declared header"),
                    )
                })?;
            self.applied_requirement(id, &header, arguments.types, arguments.type_sources)?
        } else if matches!(
            self.typed
                .compiler_primitive_schema(target)
                .map_err(|_| refuse_at(
                    id,
                    Unserved::Call("packed operation has no complete authenticated schema")
                ))?,
            Some((
                language_core::sealed_intrinsics::CompilerPrimitive::PackedInteger(_),
                _
            ))
        ) {
            if !arguments.types.is_empty()
                || !arguments.callables.is_empty()
                || !arguments.proofs.is_empty()
            {
                return Err(refuse_at(
                    id,
                    Unserved::Call("packed operation received unexpected generic arguments"),
                ));
            }
            if arguments
                .values
                .iter()
                .all(|term| matches!(term, crate::read::applications::ValueArgument::Scalar(value) if !matches!(value, semantic_vocabulary::ScalarTerm::Value { .. })))
            {
                return Ok(None);
            }
            self.packed_integer_requirement(id, target)?
        } else {
            self.application(
                id,
                target,
                ApplicationTypes::Machine(arguments.types, arguments.type_sources),
            )?
        };
        let callbacks = self.callable_application_arguments(
            id,
            callee,
            arguments.lexical_owner,
            &arguments.callables,
        )?;
        let operands = self.const_operands(id, slots, &arguments.values, source)?;
        let mut read = self.call_of_values(
            id,
            slots,
            (callee.into(), None),
            call.arguments,
            source,
            None,
            &operands,
            &arguments.const_sources,
        )?;
        let ExpressionKind::Call {
            static_reach_arguments,
            proof_arguments,
            ..
        } = &mut read.kind
        else {
            return Err(refuse_at(
                id,
                Unserved::Call("generic callback arguments lost their exact invocation"),
            ));
        };
        *static_reach_arguments = callbacks;
        *proof_arguments = arguments.proofs;
        Ok(Some(read))
    }

    fn const_operands(
        &self,
        id: MachineId,
        slots: &[Slot],
        values: &[crate::read::applications::ValueArgument],
        source: SourceOrigin,
    ) -> Checked<Vec<Expression>> {
        use semantic_vocabulary::ScalarTerm;
        let mut operands = Vec::with_capacity(values.len());
        for argument in values {
            let value = match argument {
                crate::read::applications::ValueArgument::Scalar(value) => value,
                crate::read::applications::ValueArgument::Structural { formal, carrier } => {
                    let index = slots
                        .iter()
                        .position(|slot| slot.symbol == *formal && slot.value_type == *carrier)
                        .ok_or_else(|| {
                            refuse_at(
                                id,
                                Unserved::Call(
                                    "structural static argument has no matching caller slot",
                                ),
                            )
                        })?;
                    operands.push(Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(index),
                        result: Some(*carrier),
                        source,
                    });
                    continue;
                }
            };
            let scalar_type = value.scalar_type();
            let kind = match value {
                ScalarTerm::Value { id: value, .. } => {
                    let input = self
                        .const_scope
                        .iter()
                        .find(|input| {
                            input.value == *value
                                && input.owner == id
                                && input.scalar_type == scalar_type
                        })
                        .ok_or_else(|| {
                            refuse_at(id, Unserved::Call("const actual has no caller input"))
                        })?;
                    let slot = slots
                        .iter()
                        .position(|slot| slot.symbol == input.symbol)
                        .ok_or_else(|| {
                            refuse_at(id, Unserved::Call("const actual has no caller slot"))
                        })?;
                    ExpressionKind::Slot(slot)
                }
                ScalarTerm::Integer { value, .. } => ExpressionKind::Integer(*value),
                ScalarTerm::WideInteger { value, .. } => ExpressionKind::WideInteger(value.clone()),
                ScalarTerm::Boolean(value) => ExpressionKind::Boolean(*value),
                _ => {
                    return Err(refuse_at(
                        id,
                        Unserved::Call("const actual is neither a literal nor an owned input"),
                    ));
                }
            };
            operands.push(Expression {
                call_context: None,
                kind,
                result: Some(ValueType::plain(scalar_type)),
                source,
            });
        }
        Ok(operands)
    }

    /// Bind either source form against its own authored occurrence. A generic
    /// body can invoke a rigid requirement or apply another declaration at its
    /// current parameters. Closed calls keep their selected static callback.
    fn call_binding(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: StaticArgumentCall<'_>,
        source: SourceOrigin,
    ) -> Checked<CallBinding<'t>> {
        let invocation = self.static_invocation(call);
        if let Some(formed) = self.native_borrow(id, slots, &invocation, source)? {
            return Ok(CallBinding::Generic(formed));
        }
        self.requirement_callbacks(id, invocation.target, invocation.application)?;
        if let Some(application) = self.theorem_application(id, slots, call, invocation, source)? {
            return Ok(CallBinding::Generic(application));
        }
        let build_selection = matches!(call, StaticArgumentCall::Expression(_, expression)
            if expression.build_selection.is_valid());
        let logical_header = self
            .entered_machine(invocation.target)
            .and_then(|target| self.typed.machine_by_symbol(target))
            .is_some_and(|machine| {
                self.typed
                    .machine_type_parameters(machine)
                    .iter()
                    .any(|parameter| {
                        matches!(
                            parameter.kind,
                            crate::source_state::data::TypeParameterKind::Proof { .. }
                        )
                    })
            });
        if (self.checking_generic_entry(id) || logical_header) && !build_selection {
            if let Some(read) = self.read_rigid_call(id, slots, invocation, source)? {
                return Ok(CallBinding::Generic(read));
            }
            if let Some(read) = self.generic_application_call(id, slots, &invocation, source)? {
                return Ok(CallBinding::Generic(read));
            }
        }
        let packed_target = self
            .entered_machine(invocation.target)
            .unwrap_or(invocation.target);
        if !self
            .typed
            .sealed_callable(packed_target)
            .is_some_and(|intrinsic| intrinsic.specializes_bodyless_header())
            && let Some((
                language_core::sealed_intrinsics::CompilerPrimitive::PackedInteger(primitive),
                _,
            )) = self
                .typed
                .compiler_primitive_schema(packed_target)
                .map_err(|_| {
                    refuse_at(
                        id,
                        Unserved::Call("packed operation has no complete authenticated schema"),
                    )
                })?
        {
            if matches!(call, StaticArgumentCall::Statement(_))
                || invocation.unsupported
                || invocation.runtime_receiver
            {
                return Err(refuse_at(
                    id,
                    Unserved::Call("packed operation must be called as a pure expression"),
                ));
            }
            self.direct_selection(
                id,
                invocation.target,
                invocation.selection,
                invocation.binding,
            )?;
            let target = self.call_target_symbol(id, invocation.target)?;
            self.visible_to(id, target)?;
            let immediates = if primitive.immediates() == 0 {
                self.applies_nothing(
                    id,
                    invocation.target,
                    invocation.application,
                    invocation.authored_arguments,
                )?;
                Vec::new()
            } else {
                let caller = self.machine_symbol(id)?;
                let application = self.application_arguments(
                    id,
                    caller,
                    target,
                    invocation.application,
                    invocation.authored_arguments,
                )?;
                if !application.types.is_empty()
                    || !application.callables.is_empty()
                    || !application.proofs.is_empty()
                    || application.values.len() != primitive.immediates()
                {
                    return Err(refuse_at(
                        id,
                        Unserved::Call("packed operation received unexpected generic arguments"),
                    ));
                }
                application
                    .values
                    .into_iter()
                    .map(|argument| match argument {
                        crate::read::applications::ValueArgument::Scalar(term) => Ok(term),
                        crate::read::applications::ValueArgument::Structural { .. } => {
                            Err(refuse_at(
                                id,
                                Unserved::Call("packed operation immediate must be a scalar"),
                            ))
                        }
                    })
                    .collect::<Checked<Vec<_>>>()?
            };
            let expr = self.packed_integer(
                id,
                slots,
                target,
                primitive,
                &immediates,
                invocation.arguments,
                source,
            )?;
            return Ok(CallBinding::Generic(expr));
        }
        if let Some(primitive) =
            crate::source_state::AccessorPrimitive::from_declaration(self.typed, packed_target)
                .map_err(|error| crate::reject(id, source, error.message))?
        {
            if invocation.unsupported || invocation.runtime_receiver {
                return Err(refuse_at(
                    id,
                    Unserved::Call("placed accessor primitive requires a direct call"),
                ));
            }
            self.direct_selection(
                id,
                invocation.target,
                invocation.selection,
                invocation.binding,
            )?;
            let expr = self.accessor_primitive_call(
                id,
                slots,
                primitive,
                packed_target,
                invocation.arguments,
                source,
            )?;
            return Ok(CallBinding::Generic(expr));
        }
        self.check_resident_storage(id, &invocation, source)?;
        self.applies_nothing(
            id,
            invocation.target,
            invocation.application,
            invocation.authored_arguments,
        )?;
        let (authored, binding) =
            self.static_machine_target(id, invocation.target, invocation.binder)?;
        let caller = self.machine_symbol(id)?;
        let member = self
            .typed
            .source_conformance_call_member(caller, call)
            .map_err(|reason| refuse_at(id, Unserved::Call(reason)))?;
        let declaration = member
            .filter(|selected| selected.row.realization_state == authored)
            .map_or(authored, |selected| selected.row.requirement);
        self.direct_selection(id, declaration, invocation.selection, invocation.binding)?;
        let named = member
            .map(|selected| self.named_call_target(id, call, selected))
            .transpose()?;
        let forwarded = if binding.is_some() {
            Vec::new()
        } else {
            self.forwarded_machine_binders(id, invocation.target, invocation.application)?
        };
        Ok(CallBinding::Closed {
            reach: binding,
            forwarded,
            named,
        })
    }

    fn theorem_application(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: StaticArgumentCall<'_>,
        invocation: StaticInvocation<'_>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if self
            .typed
            .proof_parameter_contract(invocation.target)
            .is_none()
        {
            return Ok(None);
        }
        let unavailable = |reason| refuse_at(id, Unserved::Call(reason));
        if self.theorem_parameters.len() != self.theorem_parameter_sources.len() {
            return Err(unavailable(
                "logical application lost its complete header correspondence",
            ));
        }
        let mut parameters = self
            .theorem_parameters
            .iter()
            .zip(&self.theorem_parameter_sources)
            .filter(|(parameter, source)| {
                parameter.machine == id && source.binder == invocation.target
            });
        let (parameter, prepared) = parameters.next().ok_or_else(|| {
            unavailable("logical parameter is outside the current declaration's exact header")
        })?;
        if parameters.next().is_some() {
            return Err(unavailable(
                "logical parameter has ambiguous header correspondence",
            ));
        }
        let proof_position = parameter.proof_position;
        let inputs = prepared.inputs.clone();
        let acknowledgement = match call {
            StaticArgumentCall::Statement(call) => call.operational_acknowledgement,
            StaticArgumentCall::Expression(_, call) => call.operational_acknowledgement,
        };
        if invocation.unsupported
            || invocation.runtime_receiver
            || acknowledgement != Default::default()
            || invocation.arguments.len() != inputs.len()
        {
            return Err(unavailable(
                "logical application carries an executable feature or another argument telescope",
            ));
        }
        // `Step::<inner>(n)` gives the contract's own proof parameters their
        // proofs, bound in the retained application below.
        let given = parameter.contract.proof_parameters.len();
        if invocation.authored_arguments.len() != given
            || (given != 0 && !invocation.application.is_valid())
        {
            return Err(unavailable(
                "logical application needs one proof for each of its contract's own proof parameters",
            ));
        }
        let mut instantiation = Vec::with_capacity(given);
        if invocation.selection.is_none() && invocation.binding.is_none() {
            return Err(unavailable(
                "logical application has no exact authored selection",
            ));
        }
        self.direct_selection(
            id,
            invocation.target,
            invocation.selection,
            invocation.binding,
        )?;
        if invocation.application.is_valid() {
            let table = &self.typed.expression_table;
            if !table.static_machine_application_is_valid(invocation.application) {
                return Err(unavailable(
                    "logical application has a stale source application",
                ));
            }
            let application = table.static_machine_application(invocation.application);
            let caller = self.machine_symbol(id)?;
            if (caller != application.lexical_owner
                && self
                    .typed
                    .machine_by_own_or_state_symbol(application.lexical_owner)
                    .map(|machine| machine.symbol)
                    != Some(caller))
                || application.registration_operation != invocation.target
                || (given == 0 && !application.arguments.is_empty())
                || !application.selected_machine_arguments.is_empty()
                || !application.input_selections.is_empty()
                || (given == 0 && !application.bindings.is_empty())
                || !application.lifetime_bindings.is_empty()
                || application.conformance_selection.is_some()
                || application.callable_contract_source.is_valid()
            {
                return Err(unavailable(
                    "logical application retains another owner, selection or static argument",
                ));
            }
            if given != 0 {
                // Each of the contract's own proof binders, in its header
                // order, has exactly one explicit proof, written in that
                // order and read as a proof argument is, one level deep.
                // The application binds none of them as a call would.
                let contract = self
                    .typed
                    .proof_parameter_contract(invocation.target)
                    .ok_or_else(|| unavailable("logical application has no declared contract"))?;
                let binders = self
                    .typed
                    .data_type_parameters
                    .span_or_empty(contract.type_parameters);
                if binders.len() != given
                    || !table
                        .static_machine_application_bindings(invocation.application)
                        .is_empty()
                {
                    return Err(unavailable(
                        "logical application needs one proof for each of its contract's own proof parameters",
                    ));
                }
                for inner in invocation.authored_arguments {
                    instantiation.push(self.theorem_source(id, inner)?);
                }
            }
        }
        // A record input is one subject for each of its scalar fields: the
        // record formal it names, read at each field's path.
        let mut arguments = Vec::new();
        let mut fields = Vec::new();
        let mut sums = Vec::new();
        for (argument, input) in invocation.arguments.iter().zip(inputs) {
            match input {
                TheoremInput::Scalar(scalar) => {
                    let expression =
                        self.expression(id, slots, *argument, Some(ValueType::plain(scalar)))?;
                    if expression.result != Some(ValueType::plain(scalar))
                        || !matches!(
                            expression.kind,
                            ExpressionKind::Integer(_)
                                | ExpressionKind::WideInteger(_)
                                | ExpressionKind::Boolean(_)
                                | ExpressionKind::Slot(_)
                        )
                    {
                        return Err(unavailable(
                            "logical subject has another fixed scalar carrier",
                        ));
                    }
                    arguments.push(expression);
                    fields.push(Vec::new());
                }
                // A sum subject is one whole value: a named sum of this
                // machine, a formal or one it establishes, whose case and
                // payloads are read at the edge.
                TheoremInput::Sum(sum) => {
                    let expression = self.expression(id, slots, *argument, None)?;
                    let named = matches!(expression.result, Some(ValueType::Record(own, Qualification::NONE, _)) if own == sum)
                        && matches!(expression.kind, ExpressionKind::Slot(slot)
                            if slots.get(slot).is_some_and(|held| !held.erased && held.borrowed.is_none()));
                    if !named {
                        return Err(unavailable(
                            "logical sum subject is not a named sum of the applying machine",
                        ));
                    }
                    sums.push(expression);
                }
                TheoremInput::Record { record, leaves } => {
                    let expression = self.expression(id, slots, *argument, None)?;
                    if !matches!(expression.result, Some(ValueType::Record(own, Qualification::NONE, _)) if own == record)
                    {
                        return Err(unavailable(
                            "logical data subject is not a named record formal",
                        ));
                    }
                    // `p.inner` names the record stored at that path of the
                    // record formal `p`: each subject is read beneath it.
                    let (root, prefix) = self.record_formal_path(id, expression)?;
                    let ExpressionKind::Slot(slot) = root.kind else {
                        return Err(unavailable(
                            "logical data subject is not a named record formal",
                        ));
                    };
                    if slots
                        .get(slot)
                        .is_none_or(|held| held.erased || held.borrowed.is_some())
                    {
                        return Err(unavailable(
                            "logical data subject is not a named record formal",
                        ));
                    }
                    for (path, _) in leaves {
                        arguments.push(root.clone());
                        fields.push(prefix.iter().copied().chain(path).collect());
                    }
                }
            }
        }
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::TheoremApplication {
                source: terminal_psi::TheoremSource::Formal(proof_position),
                arguments,
                fields,
                sums,
                instantiation,
            },
            result: None,
            source,
        }))
    }

    /// The named record beneath a chain of field projections of plain
    /// records, and the path of those fields from it, outermost first.
    fn record_formal_path(
        &self,
        id: MachineId,
        mut expression: Expression,
    ) -> Checked<(
        Expression,
        Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
    )> {
        let mut path = Vec::new();
        while let ExpressionKind::Field { base, field } = expression.kind {
            let Some(ValueType::Record(record, Qualification::NONE, _)) = base.result else {
                return Err(refuse_at(
                    id,
                    Unserved::Expression("logical data subject is a field of another carrier"),
                ));
            };
            let declared = self.data_type(id, record)?;
            let crate::StorageShape::Record(declared) = &declared.shape else {
                return Err(refuse_at(
                    id,
                    Unserved::Expression("logical data subject is a field of another carrier"),
                ));
            };
            let field = declared.get(field).ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Expression("logical data subject names no declared field"),
                )
            })?;
            path.push(semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                field.id,
            ));
            expression = *base;
        }
        path.reverse();
        Ok((expression, path))
    }

    /// Both source call forms expose one retained static application and the
    /// same authored selection. Their operands still belong to their own arena.
    pub(in crate::read) fn static_invocation<'call>(
        &self,
        call: StaticArgumentCall<'call>,
    ) -> StaticInvocation<'call>
    where
        't: 'call,
    {
        let (
            target,
            binder,
            application,
            authored_arguments,
            arguments,
            selection,
            binding,
            unsupported,
        ) = match call {
            StaticArgumentCall::Expression(_, call) => (
                call.target_symbol,
                call.static_machine_parameter,
                call.authored_machine_application,
                &call.machine_arguments[..],
                self.typed
                    .expression_table
                    .expression_handles(call.arguments),
                call.authored_call_selection,
                call.authored_call_binding,
                call.runtime_call.is_some()
                    || call.build_selection.is_valid()
                    || call.quotient_operation.is_some()
                    || call.private_layout_operation.is_some()
                    || (call.installed_interrupt_operation.is_some()
                        && !self.is_static_interrupt_install(call.target_symbol))
                    || call.layout_query.is_some()
                    || call.native_code_layout.is_some()
                    || call.static_requirement_dispatch.is_some()
                    || call.requirement_application.is_valid()
                    || call.exact_coercion_target.is_valid()
                    || call.static_machine_parameter.is_valid()
                    || !call.evidence_arguments.is_empty(),
            ),
            StaticArgumentCall::Statement(call) => (
                call.target_symbol,
                call.static_machine_parameter,
                call.authored_machine_application,
                &call.machine_arguments[..],
                self.typed
                    .statement_table
                    .expression_handles(call.arguments),
                call.authored_call_selection,
                None,
                call.runtime_call.is_some()
                    || (call.installed_interrupt_operation.is_some()
                        && !self.is_static_interrupt_install(call.target_symbol))
                    || call.static_requirement_dispatch.is_some()
                    || call.reflected_field_origin.is_some()
                    || call.static_machine_parameter.is_valid()
                    || !call.evidence_arguments.is_empty(),
            ),
        };
        let runtime_receiver = match call {
            StaticArgumentCall::Expression(_, call) => call.receiver.is_valid(),
            StaticArgumentCall::Statement(call) => {
                call.receiver_root_symbol.is_valid()
                    || call.receiver_symbol.is_valid()
                    || !call.receiver.is_empty()
            }
        };
        let receiver = match call {
            StaticArgumentCall::Expression(_, call) => self
                .typed
                .expression_table
                .name_path_node(call.receiver)
                .map(|path| path.symbol),
            StaticArgumentCall::Statement(call) => call
                .receiver_symbol
                .is_valid()
                .then_some(call.receiver_symbol),
        };
        StaticInvocation {
            target,
            binder,
            receiver,
            application,
            authored_arguments,
            arguments,
            selection,
            binding,
            unsupported,
            runtime_receiver,
        }
    }

    /// A named transition publishes the same binder contract as a call
    /// expression. Its syntax has no separate static argument application.
    pub(in crate::read) fn rigid_named_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        receiver: Option<SymbolHandle>,
        arguments: &[ExpressionHandle],
        selection: Option<AuthoredDeclarationSelectionOccurrenceId>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if !self.checking_generic_entry(id) {
            return Ok(None);
        }
        self.read_rigid_call(
            id,
            slots,
            StaticInvocation {
                target,
                binder: SymbolHandle::invalid(),
                application: StaticMachineApplicationHandle::invalid(),
                authored_arguments: &[],
                arguments,
                selection,
                binding: None,
                unsupported: false,
                runtime_receiver: false,
                receiver,
            },
            source,
        )
    }

    fn read_rigid_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        invocation: StaticInvocation<'_>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let StaticInvocation {
            target,
            binder: _,
            application,
            authored_arguments,
            arguments,
            selection,
            binding,
            unsupported,
            runtime_receiver: _,
            receiver,
        } = invocation;
        let unserved = |what| refuse_at(id, Unserved::Call(what));
        let record = if let Some(receiver) = receiver {
            self.record_requirement_signature(id, receiver, target)?
                .map(|(position, signature)| (receiver, position, signature))
        } else {
            None
        };
        let typed = self.typed;
        let owner = self.machine_symbol(id)?;
        let evidence = receiver
            .filter(|receiver| {
                typed.symbols.get(*receiver).kind == symbols::SymbolKind::ConformanceParameter
            })
            .map(|supplier| {
                typed
                    .evidence_bound_requirement(owner, supplier, target)
                    .map_err(|why| crate::read::unavailable(id, why))?
                    .map(|required| (supplier, required))
                    .ok_or_else(|| unserved("call is outside its evidence bound"))
            })
            .transpose()?;
        let requirement = if let Some((_, _, signature)) = &record {
            signature
        } else if let Some((_, required)) = &evidence {
            required.signature
        } else {
            match self.typed.evidence_requirement_declaration(target) {
                Ok(Some(requirement)) => requirement,
                Ok(None) => {
                    let contract = self
                        .symbols
                        .get(id)
                        .and_then(|owner| self.typed.machine_by_symbol(*owner))
                        .and_then(|owner| self.typed.machine_parameter_contract_in(owner, target));
                    let Some(contract) = contract else {
                        if self
                            .typed
                            .retained_static_machine_contract(target)
                            .is_some()
                        {
                            return Err(unserved(
                                "static machine parameter outside its declaration scope",
                            ));
                        }
                        return Ok(None);
                    };
                    contract.signature()
                }
                Err(_) => {
                    return Err(unserved(
                        "implementation parameter child with no requirement",
                    ));
                }
            }
        };
        if unsupported {
            return Err(unserved("rigid parameter call with another call feature"));
        }
        // Both source forms keep their real authored selection. A call with
        // no binding record cannot acquire one from its target's spelling.
        if selection.is_none() && binding.is_none() {
            return Err(unserved(
                "rigid parameter call not bound to its requirement",
            ));
        }
        self.direct_selection(id, target, selection, binding)?;
        let own_parameters = self.typed.state_signature_type_parameters(requirement);
        let has_unbound_type_parameters = own_parameters.iter().any(|parameter| {
            parameter.kind == crate::source_state::data::TypeParameterKind::Type
                && !self
                    .scope
                    .iter()
                    .any(|(binder, _)| *binder == parameter.symbol)
        });
        let CallableParameterArguments {
            types: supplied_types,
            type_sources: supplied_type_sources,
            values: value_arguments,
        } = if has_unbound_type_parameters {
            self.callable_parameter_arguments(
                id,
                target,
                requirement,
                application,
                authored_arguments,
                source,
            )?
        } else {
            let binders = self.requirement_binders(id, requirement)?;
            let value_arguments = self.static_value_arguments(
                id,
                &binders,
                requirement.symbol,
                application,
                authored_arguments,
                false,
            )?;
            CallableParameterArguments {
                types: Vec::new(),
                type_sources: Vec::new(),
                values: value_arguments,
            }
        };
        let callee = if let Some((receiver, position, _)) = record.as_ref() {
            self.record_requirement(*receiver, *position, requirement, &value_arguments)?
        } else if let Some((supplier, required)) = evidence {
            // The law's type parameters and its sibling comparison belong to
            // this application of this evidence binder.
            let mut supplied = Vec::new();
            for parameter in typed.trait_type_parameters(required.application.declaration) {
                if parameter.kind == crate::source_state::data::TypeParameterKind::Type {
                    let reference = required
                        .application
                        .parameter_argument(typed, parameter.symbol);
                    supplied.push((parameter.symbol, self.value_type(id, reference)?));
                }
            }
            let enclosing = self.scope.len();
            self.scope.extend(supplied);
            let previous = self.clause_supplier.replace(supplier);
            let callee = self.binder_requirement(target, requirement, &value_arguments);
            self.clause_supplier = previous;
            self.scope.truncate(enclosing);
            callee?
        } else if self
            .typed
            .retained_static_machine_contract(target)
            .is_some()
        {
            if supplied_types.is_empty() {
                self.binder_requirement(target, requirement, &value_arguments)?
            } else {
                let next_source = self.extended_source_scope(supplied_type_sources);
                let outer_source = std::mem::replace(&mut self.source_scope, next_source);
                let enclosing = self.scope.len();
                self.scope.extend(supplied_types);
                let callee = self.binder_requirement(target, requirement, &value_arguments);
                self.scope.truncate(enclosing);
                self.source_scope = outer_source;
                callee?
            }
        } else {
            self.requirement(requirement, &value_arguments)?
        };
        let mut parameter = receiver.unwrap_or(target);
        while parameter.is_valid() && self.static_parameter_position(owner, parameter).is_none() {
            parameter = self.typed.symbols.get(parameter).parent;
        }
        let position = parameter
            .is_valid()
            .then(|| self.static_reach_parameter(id, parameter, callee))
            .transpose()?;
        let mut call = self.call_of(id, slots, (callee.into(), None), arguments, source, None)?;
        if let Some(position) = position {
            let ExpressionKind::Call {
                static_reach_binding,
                ..
            } = &mut call.kind
            else {
                return Err(unserved("abstract callback lost its exact invocation"));
            };
            *static_reach_binding = Some(position);
        }
        Ok(Some(call))
    }

    /// Read the explicit type and scalar arguments supplied to a call through a
    /// generic callable parameter (`V::<u32>(a)`), keeping the callable's own
    /// binders distinct from any enclosing declaration binders.
    fn callable_parameter_arguments(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
        requirement: &crate::source_state::signature::StateSignature,
        application_handle: StaticMachineApplicationHandle,
        authored_arguments: &[StaticMachineArgument],
        source: SourceOrigin,
    ) -> Checked<CallableParameterArguments> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::static_applications::StaticMachineBindingValue;
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let parameters = self.typed.state_signature_type_parameters(requirement);
        let table = &self.typed.expression_table;
        if !application_handle.is_valid() {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "call to generic callable `{}` requires {} static argument(s)",
                    self.typed.symbols.name(target),
                    parameters.len(),
                ),
            ));
        }
        if !table.static_machine_application_is_valid(application_handle) {
            return unserved("generic callable call with a stale application");
        }
        let application = table.static_machine_application(application_handle);
        if !application.selected_machine_arguments.is_empty()
            || !application.input_selections.is_empty()
            || !application.lifetime_bindings.is_empty()
            || application.conformance_selection.is_some()
            || application.callable_contract_source.is_valid()
        {
            return unserved("generic callable call with a static application feature");
        }
        let arguments = table.static_machine_application_arguments(application_handle);
        let bindings = table.static_machine_application_bindings(application_handle);
        if !authored_arguments.is_empty() && authored_arguments != arguments {
            return unserved(
                "generic callable call whose static arguments differ from its application",
            );
        }
        if arguments.len() != parameters.len() {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "call to generic callable `{}` requires {} static argument(s) and received {}",
                    self.typed.symbols.name(target),
                    parameters.len(),
                    arguments.len(),
                ),
            ));
        }
        if bindings.len() != parameters.len()
            || application.binding_declaration != requirement.symbol
        {
            return unserved("generic callable call lost its prepared static bindings");
        }
        let mut supplied_types = Vec::new();
        let mut supplied_type_sources = Vec::new();
        let mut value_arguments = Vec::new();
        for parameter in parameters {
            let mut matching = bindings
                .iter()
                .filter(|binding| binding.parameter == parameter.symbol);
            let (Some(binding), None) = (matching.next(), matching.next()) else {
                return unserved("generic callable call lost a declared binder");
            };
            match (&parameter.kind, &binding.value) {
                (TypeParameterKind::Type, StaticMachineBindingValue::Type(reference)) => {
                    let value_type = self.value_type(id, *reference)?;
                    supplied_types.push((parameter.symbol, value_type));
                    supplied_type_sources.push((parameter.symbol, *reference));
                }
                (
                    TypeParameterKind::Const { type_reference }
                    | TypeParameterKind::Value { type_reference },
                    StaticMachineBindingValue::Const(reference),
                ) => {
                    let scalar_type = self.scalar_type(id, *type_reference)?;
                    let value = self.bound_scalar_value(id, scalar_type, *reference, true)?;
                    value_arguments.push(value);
                }
                _ => {
                    return unserved("generic callable call with unsupported static parameter");
                }
            }
        }
        Ok(CallableParameterArguments {
            types: supplied_types,
            type_sources: supplied_type_sources,
            values: value_arguments,
        })
    }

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

    fn check_lent_actuals(
        &self,
        id: MachineId,
        slots: &[Slot],
        read: &[Expression],
    ) -> Checked<()> {
        lent_storage_is_untouched(
            id,
            read,
            &self.captures,
            |place| place.result.is_some_and(|held| self.is_borrowed_view(held)),
            |slot| {
                slots
                    .get(slot)
                    .is_some_and(|held| held.borrowed == Some(ReferenceAccess::Shared))
            },
            |record, field| match record {
                ValueType::Record(row, _, _) => match &self.data_type(id, row).ok()?.shape {
                    crate::StorageShape::Record(fields) => fields.get(field).map(|field| field.id),
                    _ => None,
                },
                _ => None,
            },
        )
    }

    fn packed_integer(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        primitive: language_core::sealed_intrinsics::PackedIntegerPrimitive,
        immediates: &[semantic_vocabulary::ScalarTerm],
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use language_core::sealed_intrinsics::PackedIntegerPrimitive;
        use semantic_vocabulary::{
            IntegerValue, PackedIntegerBinaryOperation, PackedIntegerUnaryOperation, ScalarTerm,
        };
        let (checked_primitive, signature) =
            self.packed_integer_signature(id, target, immediates)?;
        if checked_primitive != primitive || arguments.len() != primitive.inputs() {
            return Err(refuse_at(
                id,
                Unserved::Typing("packed operation argument count"),
            ));
        }
        let mut indices = Vec::with_capacity(immediates.len());
        for term in immediates {
            let ScalarTerm::Integer {
                value: IntegerValue::Unsigned(value),
                ..
            } = term
            else {
                return Err(refuse_at(
                    id,
                    Unserved::Call("packed immediate must be a concrete constant below 16"),
                ));
            };
            let index = u8::try_from(*value)
                .ok()
                .filter(|&index| index < 16)
                .ok_or_else(|| {
                    crate::reject(
                        id,
                        source,
                        "packed operation immediate must be less than 16",
                    )
                })?;
            indices.push(index);
        }
        let operation = match primitive {
            PackedIntegerPrimitive::WrappingAddI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddI16x8,
                )
            }
            PackedIntegerPrimitive::WrappingSubI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubI16x8,
                )
            }
            PackedIntegerPrimitive::UnpackLowWords
            | PackedIntegerPrimitive::UnpackHighWords
            | PackedIntegerPrimitive::UnpackLowDoublewords
            | PackedIntegerPrimitive::UnpackHighDoublewords
            | PackedIntegerPrimitive::UnpackLowQuadwords
            | PackedIntegerPrimitive::UnpackHighQuadwords => {
                let lanes = primitive.interleaved_lanes().ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Call("packed interleave has no lane selection"),
                    )
                })?;
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::ShuffleI16x8 { lanes },
                )
            }
            PackedIntegerPrimitive::ShiftRightI16x8 => {
                let [count] = indices.as_slice() else {
                    return Err(refuse_at(
                        id,
                        Unserved::Call("packed shift requires 1 shift count"),
                    ));
                };
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { count: *count },
                )
            }
            PackedIntegerPrimitive::WidenU8x8ToI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::WidenU8x8ToI16x8,
            ),
            PackedIntegerPrimitive::NarrowI16x8ToU8x8Saturating => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating,
                )
            }
            PackedIntegerPrimitive::WidenU8x4ToI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::WidenU8x4ToI16x8,
            ),
            PackedIntegerPrimitive::NarrowI16x8ToU8x4Saturating => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating,
                )
            }
            PackedIntegerPrimitive::LoadI16x4ZeroExtend => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::LoadI16x4ZeroExtend,
                )
            }
            PackedIntegerPrimitive::WrappingAddU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddU8x16,
                )
            }
            PackedIntegerPrimitive::MinI16x8 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MinI16x8)
            }
            PackedIntegerPrimitive::CmpGtI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpGtI16x8,
            ),
            PackedIntegerPrimitive::BitAndI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndI16x8,
            ),
            PackedIntegerPrimitive::BitAndNotI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndNotI16x8,
            ),
            PackedIntegerPrimitive::AbsI16x8 => {
                crate::body::PackedIntegerOperation::Unary(PackedIntegerUnaryOperation::AbsI16x8)
            }
        };
        let free = self.machine_lifetimes(target);
        let mut bound = crate::read::regions::Substitution::new();
        let mut operands = Vec::with_capacity(arguments.len());
        for (position, argument) in arguments.iter().enumerate() {
            let declared = signature.parameters[position];
            let borrowed = &signature.borrowed[position];
            let contextual = self.argument_context(declared, &free, &bound);
            let (mut lent, _) = self.lent(id, slots, *argument, borrowed, contextual)?;
            lent.result = self.borrowed_argument_type(id, slots, &lent, contextual, borrowed)?;
            let ExpressionKind::Borrow { place, .. } = &lent.kind else {
                return Err(refuse_at(
                    id,
                    Unserved::Typing("packed operand without a shared loan"),
                ));
            };
            let actual = self.loan_regions(id, slots, place)?;
            self.unify_regions(id, &free, borrowed.regions, actual, &mut bound)?;
            if let Some(actual) = lent.result {
                self.unify(id, &free, declared, actual, &mut bound)?;
            }
            let expected = self.substitute(declared, &bound);
            if !self.same_type(lent.result, expected) {
                return Err(self.mistyped(
                    id,
                    argument_source(&lent),
                    crate::read::rejections::Destination::Parameter,
                    Some(expected),
                    lent.result,
                    "packed operation operand",
                ));
            }
            operands.push(lent);
        }
        self.check_lent_actuals(id, slots, &operands)?;
        Ok(Expression {
            source,
            call_context: None,
            result: signature.result,
            kind: ExpressionKind::PackedInteger {
                operation,
                operands,
            },
        })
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
            return Err(refuse_at(
                id,
                Unserved::Call("static call changed its selected target"),
            ));
        }
        if !target.is_valid() {
            return Err(refuse_at(id, Unserved::Spelling("callee without a symbol")));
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
                        refuse_at(
                            id,
                            Unserved::Call("static call argument lost its authored selection"),
                        )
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

    /// A lexical helper uses its enclosing declaration's exact static binders.
    /// The same tuple reader handles both explicit and inherited applications.
    fn inherited_application_arguments(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<Option<crate::read::applications::ApplicationArguments<'t>>> {
        if !self.checking_generic_entry(id) {
            return Ok(None);
        }
        let Some(caller) = self.symbols.get(id).copied() else {
            return Ok(None);
        };
        let Some(machine) = self.typed.machine_by_symbol(target) else {
            return Ok(None);
        };
        let parameters = self.typed.machine_type_parameters(machine);
        // Siblings and recursive helpers inherit the same declarations too.
        // Match those declarations, rather than requiring the caller to own
        // the callee; ordinary visibility still controls which helper is callable.
        if (parameters.is_empty() && !self.shares_enclosing_map(id, target))
            || !machine.conformance_bounds.is_empty()
            || !parameters.iter().all(|parameter| {
                self.typed.symbols.get(parameter.symbol).parent != target
                    && self
                        .typed
                        .declaration_type_parameters(caller)
                        .iter()
                        .any(|actual| actual == parameter)
            })
        {
            return Ok(None);
        }
        // The theorem and this lexical step share the very same mathematical
        // binders. Its open declaration checks the step at those binders.
        if self.open_type_template(machine) && self.in_named_law(machine) {
            return Ok(None);
        }
        self.application_arguments(
            id,
            caller,
            target,
            StaticMachineApplicationHandle::invalid(),
            &[],
        )
        .map(Some)
    }

    /// Resolve the same exact entry identity for direct and selected calls.
    /// Selection decides which contract is exposed; it does not change which
    /// source machine owns this entry state.
    pub(in crate::read) fn call_target_symbol(
        &self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<SymbolHandle> {
        Ok(match self.typed.symbols.get(target).kind {
            SymbolKind::Machine => target,
            SymbolKind::State => {
                let parent = self.typed.symbols.get(target).parent;
                let (_, state) = self.declaration(id, parent)?;
                if state.symbol != target {
                    return Err(crate::read::rejections::call_inside_a_machine_body(id));
                }
                parent
            }
            other => {
                return Err(refuse_at(id, Unserved::Call(symbol_kind(other))));
            }
        })
    }

    /// Refuses a call from machine `id` to a machine of another package that
    /// is not public. Which package a declaration belongs to is the package
    /// of the source file its symbol was declared in, as for subjects
    /// (`subjects`); a declaration with no source file cannot be placed and
    /// is refused. Resolution supplies identity, not permission: modules.md,
    /// "Visibility" makes independently nameable machines private unless
    /// public, regardless of their qualifier or argument types.
    pub(in crate::read) fn visible_to(&self, id: MachineId, callee: SymbolHandle) -> Checked<()> {
        self.visible_to_from(id, callee, None)
    }

    fn visible_to_from(
        &self,
        id: MachineId,
        callee: SymbolHandle,
        selection: Option<AuthoredDeclarationSelection>,
    ) -> Checked<()> {
        // A machine stage 04 generated is called as its authored template,
        // whose visibility it has.
        let declared = crate::template_of(self.typed, callee).unwrap_or(callee);
        let (declaration, is_public) = self
            .typed
            .machine_by_own_or_state_symbol(declared)
            .map(|declaration| (declaration.symbol, declaration.is_public))
            .or_else(|| {
                self.typed
                    .trait_machine_signature(callee)
                    .map(|(owner, _)| (callee, owner.is_public))
            })
            .or_else(|| {
                self.typed
                    .conformance_by_symbol(callee)
                    .map(|declaration| (declaration.symbol, declaration.is_public))
            })
            .ok_or_else(|| refuse_at(id, Unserved::Call("target has no callable declaration")))?;
        self.visible_declaration_from(id, declaration, is_public, selection)
    }

    /// Visibility follows the selected public declaration. A named map may
    /// demand its private body, while a direct call still checks the body's
    /// own declaration above.
    fn visible_declaration_to(
        &self,
        id: MachineId,
        callee: SymbolHandle,
        is_public: bool,
    ) -> Checked<()> {
        self.visible_declaration_from(id, callee, is_public, None)
    }

    fn visible_declaration_from(
        &self,
        id: MachineId,
        callee: SymbolHandle,
        is_public: bool,
        selection: Option<AuthoredDeclarationSelection>,
    ) -> Checked<()> {
        if is_public {
            return Ok(());
        }
        let violation = |rule| {
            Err(terminal_check_tables::Refusal::at(
                terminal_check_tables::RefusalReason::Violation,
                id.into(),
                rule,
            )
            .with_source_span(selection.map(|selection| selection.source_span())))
        };
        if selection.is_some_and(|selection| {
            selection.exposure() == AuthoredDeclarationSelectionExposure::PublicInterface
        }) {
            return violation("a public interface cannot select a private machine");
        }
        let symbols = &self.typed.symbols;
        // A machine stage 04 generated belongs where its declaration does.
        let package = |symbol: SymbolHandle| {
            let symbol = crate::template_of(self.typed, symbol).unwrap_or(symbol);
            symbol
                .is_valid()
                .then(|| symbols.symbol_provenance_source_span(symbol))
                .flatten()
                .and_then(|span| symbols.source_file(span))
                .map(|file| (file.origin, file.package_identity))
        };
        let caller = match selection {
            Some(selection) => symbols
                .source_file(selection.source_span())
                .map(|file| (file.origin, file.package_identity)),
            None => self.symbols.get(id).copied().and_then(package),
        };
        match (caller, package(callee)) {
            (Some(caller), Some(callee)) if caller == callee => Ok(()),
            (Some(_), Some(_)) => violation("cannot call a private machine of another package"),
            _ => Err(refuse_at(
                id,
                Unserved::Call("call between declarations without a source file"),
            )),
        }
    }

    /// The call of `callee`, a machine or a requirement already read.
    ///
    /// A callee generic over lifetimes (`machine wrap<'a>(..)`) has a
    /// signature in its own regions; the call instantiates them with the
    /// caller's (`regions`). The region each of the callee's parameters
    /// stands for is taken from `expected`, the type the caller expects of
    /// the result, then from each argument as it is read, and every formal
    /// is read at the regions bound so far, so a literal argument is a value
    /// of the region its formal is at. Once every argument is read, each
    /// must be its formal at the bound regions, and the result is the
    /// callee's at them. A result lifetime no input carries is chosen by
    /// the caller: by the expected type, or else by the result's first use.
    fn call_of(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        (callee, required_contract): (CallTarget, Option<semantic_vocabulary::ContractId>),
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
    ) -> Checked<Expression> {
        self.call_of_values(
            id,
            slots,
            (callee, required_contract),
            arguments,
            source,
            expected,
            &[],
            &[],
        )
    }

    fn call_of_values(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        (callee, required_contract): (CallTarget, Option<semantic_vocabulary::ContractId>),
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<ValueType>,
        const_values: &[Expression],
        const_sources: &[(SymbolHandle, TypeReferenceHandle)],
    ) -> Checked<Expression> {
        let signature = self
            .source_call_signature(id, &callee, required_contract)?
            .clone();
        self.call_with_signature_values(
            id,
            slots,
            (callee, required_contract),
            signature,
            arguments,
            source,
            expected,
            const_values,
            const_sources,
        )
    }

    pub(in crate::read) fn source_call_signature(
        &self,
        id: MachineId,
        callee: &CallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
    ) -> Checked<&Signature> {
        if let Some(required) = required_contract {
            let contract =
                terminal_check_tables::row(&self.declarations, required, id, Construct::Machine)?;
            let Some(crate::read::DeclarationSelection { caller, body, .. }) = &contract.selection
            else {
                return Err(refuse_at(
                    id,
                    Unserved::Call("selected call has no exact public declaration association"),
                ));
            };
            if *caller != id || !matches!(callee, CallTarget::Machine(machine) if machine == body) {
                return Err(refuse_at(
                    id,
                    Unserved::Call("selected call changes its public contract body or caller"),
                ));
            }
            return Ok(&contract.signature);
        }
        match callee {
            CallTarget::Machine(machine) => {
                terminal_check_tables::row(&self.signatures, *machine, id, Construct::Machine)
            }
            CallTarget::Boundary { boundary, .. } => {
                self.boundaries.signature(*boundary).ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Call("boundary has no exact retained signature"),
                    )
                })
            }
            CallTarget::Selected { contract, .. } => self
                .callables
                .contracts
                .get(*contract)
                .map(|row| &row.signature)
                .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Call("selected call has no exact retained contract signature"),
                    )
                }),
        }
    }

    fn runtime_call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        runtime: crate::source_state::callable_values::RuntimeCallBinding,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<ValueType>,
    ) -> Checked<Expression> {
        let scalar_type = self.callable_type(id, runtime.contract)?;
        let semantic_vocabulary::ScalarType::Callable(contract) = scalar_type else {
            return Err(refuse_at(
                id,
                Unserved::Typing("runtime call has no callable contract"),
            ));
        };
        let callable = self.expression(
            id,
            slots,
            runtime.callee,
            Some(ValueType::plain(scalar_type)),
        )?;
        if callable.result != Some(ValueType::plain(scalar_type)) {
            return Err(refuse_at(
                id,
                Unserved::Typing("runtime callee contract differs from the call"),
            ));
        }
        let signature = self
            .callables
            .contracts
            .get(contract)
            .ok_or_else(|| refuse_at(id, Unserved::Call("runtime callable contract is missing")))?
            .signature
            .clone();
        self.call_with_signature(
            id,
            slots,
            (
                CallTarget::Selected {
                    callable: Box::new(callable),
                    contract,
                },
                None,
            ),
            signature,
            arguments,
            source,
            expected,
        )
    }

    pub(in crate::read) fn call_with_signature(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        (callee, required_contract): (CallTarget, Option<semantic_vocabulary::ContractId>),
        signature: Signature,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<ValueType>,
    ) -> Checked<Expression> {
        self.call_with_signature_values(
            id,
            slots,
            (callee, required_contract),
            signature,
            arguments,
            source,
            expected,
            &[],
            &[],
        )
    }

    /// The type in a static argument can itself contain named lifetimes.
    /// A specialized signature binds those names at the authored occurrence
    /// before checking the runtime arguments and result.
    fn declared_call_regions(
        &self,
        id: MachineId,
        target: SymbolHandle,
        source: SourceOrigin,
    ) -> Checked<(
        Vec<crate::source_state::type_identity::LifetimeParameterIdentity>,
        crate::read::regions::Substitution,
    )> {
        use crate::source_state::{SourceNode, statement::StatementNode};
        let application = match source.node().map(|(_, node)| node) {
            Some(SourceNode::Expression(expression))
                if self.typed.expression_table.expression_is_valid(expression) =>
            {
                match self.typed.expression_table.expression(expression) {
                    ExpressionNode::Call(call) => call.authored_machine_application,
                    _ => StaticMachineApplicationHandle::invalid(),
                }
            }
            Some(SourceNode::Statement(statement))
                if self.typed.statement_table.statement_is_valid(statement) =>
            {
                match self.typed.statement_table.statement(statement) {
                    StatementNode::Call(call) => call.authored_machine_application,
                    _ => StaticMachineApplicationHandle::invalid(),
                }
            }
            _ => StaticMachineApplicationHandle::invalid(),
        };
        let mut free = self.machine_lifetimes(target);
        let bound: crate::read::regions::Substitution = self
            .typed
            .specialization_type_argument_regions(target, application)
            .map_err(|reason| refuse_at(id, Unserved::Call(reason)))?
            .into_iter()
            .map(|(formal, actual)| (formal, crate::read::regions::Region::Parameter(actual)))
            .collect();
        // A static type argument has already fixed these formals. Runtime
        // operands must have that region, just as for a named parameter.
        free.retain(|parameter| !bound.iter().any(|(fixed, _)| fixed == parameter));
        Ok((free, bound))
    }

    fn call_with_signature_values(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        (callee, required_contract): (CallTarget, Option<semantic_vocabulary::ContractId>),
        signature: Signature,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<ValueType>,
        const_values: &[Expression],
        const_sources: &[(SymbolHandle, TypeReferenceHandle)],
    ) -> Checked<Expression> {
        let (free, mut bound) = if let Some(required) = required_contract {
            let signature = self
                .declarations
                .get(required)
                .map(|contract| contract.source)
                .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Declaration("selected call lost its public requirement"),
                    )
                })?;
            self.declared_call_regions(id, signature.symbol, source)?
        } else {
            match &callee {
                CallTarget::Machine(machine) => {
                    let symbol = self
                        .symbols
                        .get(*machine)
                        .copied()
                        .unwrap_or_else(SymbolHandle::invalid);
                    self.declared_call_regions(id, symbol, source)?
                }
                CallTarget::Boundary { boundary, .. } => {
                    let declaration = self
                        .boundaries
                        .row(*boundary)
                        .ok_or_else(|| {
                            refuse_at(id, Unserved::Call("boundary lifetime owner is absent"))
                        })?
                        .source;
                    self.declared_call_regions(id, declaration, source)?
                }
                CallTarget::Selected { contract, .. } => {
                    let contract = self.callables.contracts.get(*contract).ok_or_else(|| {
                        refuse_at(id, Unserved::Call("callable lifetime contract is absent"))
                    })?;
                    (contract.lifetimes.clone(), Vec::new())
                }
            }
        };
        let formals: Vec<_> = signature
            .parameters
            .iter()
            .enumerate()
            .map(|(position, formal)| {
                (
                    *formal,
                    signature.is_erased(position),
                    signature.borrowed(position).cloned(),
                )
            })
            .collect();
        let declared_result = signature.result;
        if formals.len() != arguments.len() + const_values.len() {
            return Err(refuse_at(id, Unserved::Typing("argument count")));
        }
        if !free.is_empty()
            && let (Some(result), Some(expected)) = (declared_result, expected)
        {
            self.unify(id, &free, result, expected, &mut bound)?;
        }
        if let Some(span) = source.span() {
            // A boundary requirement has no `MachineNames` of its own, so
            // the caller records the name it called.
            let callee = match &callee {
                CallTarget::Machine(machine) => self.symbols.get(*machine).copied(),
                CallTarget::Boundary { boundary, .. } => {
                    self.boundaries.row(*boundary).map(|row| row.source)
                }
                CallTarget::Selected { .. } => None,
            }
            .filter(|symbol| symbol.is_valid())
            .map(|symbol| self.typed.symbols.name(symbol).to_owned());
            let typed = self.typed;
            if let Some(names) = self.machine_names_mut(id) {
                let shown = arguments
                    .iter()
                    .map(|argument| typed.expression_table.display_name(*argument))
                    .collect();
                names.calls.push((span, shown));
                names.callees.extend(callee.map(|name| (span, name)));
            }
        }
        let mut read = Vec::with_capacity(arguments.len());
        let mut emitted_results = Vec::with_capacity(arguments.len());
        let mut lenders = Vec::new();
        for (argument, (declared, erased, borrowed)) in arguments.iter().zip(&formals) {
            let formal = self.substitute(*declared, &bound);
            let context = self
                .instantiated_call_type(id, &callee, formal, const_sources)?
                .unwrap_or(formal);
            let formal = &self.argument_context(context, &free, &bound);
            // The argument for an erased formal is a term, not a
            // computation; the argument for a borrowed formal is a loan of
            // a place.
            // A proof-only theorem's record subjects already name mathematical
            // values. Resolve a constructor field through its typed receiver.
            let proof_subject = *erased
                && self.mathematical
                && formal.scalar().is_none()
                && self
                    .typed
                    .machine_by_symbol(self.machine_symbol(id)?)
                    .is_some_and(|machine| self.in_named_law(machine))
                && match self.node(id, *argument)? {
                    ExpressionNode::Name(_) => true,
                    ExpressionNode::Member(member) => {
                        member.case_variant.is_some()
                            && member.selection.field_symbol().is_valid()
                            && matches!(
                                self.node(id, member.receiver)?,
                                ExpressionNode::Name(_) | ExpressionNode::SavedSubject(_)
                            )
                    }
                    _ => false,
                };
            let (expr, emitted_result) = if *erased && !proof_subject {
                let expr = self.erased_term(id, slots, *argument, formal.scalar())?;
                let result = expr.result;
                (expr, result)
            } else if let Some(borrowed) = borrowed {
                let (mut lent, lender) = self.lent(id, slots, *argument, borrowed, *formal)?;
                let emitted_result = lent.result;
                lent.result = self.borrowed_argument_type(id, slots, &lent, *formal, borrowed)?;
                // Its position among the runtime actuals, as the invocation
                // row counts them: erased arguments are not actuals.
                let actual = formals[..read.len()]
                    .iter()
                    .filter(|(_, erased, _)| !erased)
                    .count();
                lenders.push((actual, lender));
                (lent, emitted_result)
            } else {
                let expr = self.expression(id, slots, *argument, Some(*formal))?;
                let result = expr.result;
                (expr, result)
            };
            read.push(expr);
            emitted_results.push(emitted_result);
            if !free.is_empty()
                && let Some(borrowed) = borrowed
                && let Some(Expression {
                    kind: ExpressionKind::Borrow { place, .. },
                    ..
                }) = read.last()
            {
                let actual = self.loan_regions(id, slots, place)?;
                self.unify_regions(id, &free, borrowed.regions, actual, &mut bound)?;
            }
            if !free.is_empty()
                && let Some(actual) = read.last().and_then(|argument| argument.result)
            {
                self.unify(id, &free, *declared, actual, &mut bound)?;
            }
        }
        read.extend_from_slice(const_values);
        emitted_results.extend(const_values.iter().map(|value| value.result));
        self.check_lent_actuals(id, slots, &read)?;
        if let Some(span) = source.span()
            && let Some(names) = self.machine_names_mut(id)
        {
            for (position, lender) in lenders {
                names.loans.push((span, position, lender));
            }
        }
        if formals.len() != read.len() {
            return Err(refuse_at(id, Unserved::Typing("argument types")));
        }
        let mut nominal_types = Vec::new();
        let mut structural_ordinal = 0;
        for (((declared, erased, borrowed), actual), emitted_result) in
            formals.iter().zip(&read).zip(&emitted_results)
        {
            let formal = self.substitute(*declared, &bound);
            let mut nominal_agrees = false;
            if !erased && (borrowed.is_some() || matches!(formal, ValueType::Record(..))) {
                if let Some(argument) = self.nominal_call_type(
                    id,
                    &callee,
                    terminal_psi::generic_calls::CallTypePosition::Parameter(structural_ordinal),
                    *emitted_result,
                    formal,
                    const_values,
                    const_sources,
                    slots,
                )? {
                    nominal_agrees = argument.agrees();
                    nominal_types.push(argument);
                }
                structural_ordinal += 1;
            }
            let agrees = if borrowed.is_some() {
                self.same_type(actual.result, formal)
            } else {
                self.agrees(actual.result, Some(formal))
            };
            let agrees = agrees
                || nominal_agrees
                || self.const_array_argument_agrees(
                    id,
                    &callee,
                    actual.result,
                    formal,
                    const_values,
                    slots,
                );
            if !agrees {
                if borrowed.as_ref().is_some_and(|borrowed| {
                    borrowed.referent == crate::body::BorrowedReferent::Slice
                }) && let ExpressionKind::Borrow { access, place, .. } = &actual.kind
                    && let Some(place_type) = place.result
                    && let Some(rejection) = self.fixed_array_slice_rejection(
                        id,
                        place.source,
                        formal,
                        place_type,
                        Some(*access),
                    )
                {
                    return Err(rejection);
                }
                return Err(self.mistyped(
                    id,
                    argument_source(actual),
                    crate::read::rejections::Destination::Parameter,
                    Some(formal),
                    actual.result,
                    "argument types",
                ));
            }
        }
        // A lifetime the result names and no formal carries is the caller's
        // to choose: lifetimes.md, "Caller-chosen result lifetimes": "A
        // lifetime that a machine binds and no input carries is chosen
        // independently by each caller: the call instantiates it from the
        // result's use". Where the caller expected a type, that type chose
        // it above. Otherwise it is a region the first place the result
        // meets decides, as the region of a local written without a
        // lifetime is. Choosing it promises nothing about the callee: its
        // body is judged against that lifetime as a parameter it knows
        // nothing about, so only a view valid at every choice is returned.
        for parameter in &free {
            let chosen_by_caller = !formals.iter().any(|(formal, _, borrowed)| {
                self.names_any(*formal, &[*parameter])
                    || borrowed.as_ref().is_some_and(|borrowed| {
                        self.regions_name_any(borrowed.regions, &[*parameter])
                    })
            }) && declared_result
                .is_some_and(|result| self.names_any(result, &[*parameter]))
                && !bound.iter().any(|(known, _)| known == parameter);
            if chosen_by_caller {
                let chosen = self.fresh_region();
                bound.push((*parameter, chosen));
            }
        }
        let mut result = declared_result.map(|result| self.substitute(result, &bound));
        if let Some(declared) = result
            && let Some(instantiated) =
                self.instantiated_call_type(id, &callee, declared, const_sources)?
        {
            let correspondence = self
                .nominal_call_type(
                    id,
                    &callee,
                    terminal_psi::generic_calls::CallTypePosition::Result,
                    Some(instantiated),
                    declared,
                    const_values,
                    const_sources,
                    slots,
                )?
                .filter(|row| row.agrees())
                .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Call("nominal result lost its complete type correspondence"),
                    )
                })?;
            nominal_types.push(correspondence);
            result = Some(instantiated);
        }
        // Binding is an invocation relation, even when a recursive call's
        // actual region has the same declaration identity as a free formal.
        // Test missing bindings on the declared result, before substitution.
        let unbound: Vec<_> = free
            .iter()
            .copied()
            .filter(|parameter| !bound.iter().any(|(known, _)| known == parameter))
            .collect();
        if declared_result.is_some_and(|result| self.names_any(result, &unbound)) {
            return Err(refuse_at(
                id,
                Unserved::Typing("result lifetime that no argument supplies"),
            ));
        }
        if !nominal_types.is_empty() {
            self.nominal_calls
                .push(crate::read::nominal_applications::NominalCallSource {
                    caller: id,
                    source,
                    types: nominal_types,
                });
        }
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                callee,
                required_contract,
                static_reach_binding: None,
                static_reach_arguments: Vec::new(),
                forwarded_binders: Vec::new(),
                proof_arguments: Vec::new(),
                arguments: read,
                designated: None,
            },
            result,
            source,
        })
    }

    fn const_array_argument_agrees(
        &self,
        caller: MachineId,
        callee: &CallTarget,
        actual: Option<ValueType>,
        expected: ValueType,
        values: &[Expression],
        slots: &[Slot],
    ) -> bool {
        let CallTarget::Machine(callee) = callee else {
            return false;
        };
        let callee = *callee;
        let (Some(ValueType::Record(actual, aq, ar)), ValueType::Record(expected, eq, er)) =
            (actual, expected)
        else {
            return false;
        };
        if aq != eq || ar != er || values.is_empty() {
            return false;
        }
        // Arguments append scalar consts in signature order. Match an extent
        // to its supplied value through the same formal numbering as the contract.
        let Some(signature) = self.signatures.get(callee) else {
            return false;
        };
        let formals = signature.formal_values();
        let Some(first_const) = formals.len().checked_sub(values.len()) else {
            return false;
        };
        let const_formals = &formals[first_const..];
        self.array_argument_storage_matches(actual, expected, |al, el| {
            if let terminal_psi::ArrayExtent::Parameter { owner, value } = el {
                if *owner != callee {
                    return false;
                }
                let Some(position) = const_formals
                    .iter()
                    .position(|formal| *formal == Some(*value))
                else {
                    return false;
                };
                match (al, values.get(position).map(|value| &value.kind)) {
                    (
                        terminal_psi::ArrayExtent::Parameter { owner, value },
                        Some(ExpressionKind::Slot(slot)),
                    ) if *owner == caller => slots.get(*slot).is_some_and(|slot| {
                        self.const_scope.iter().any(|input| {
                            input.owner == caller
                                && input.value == *value
                                && input.symbol == slot.symbol
                        })
                    }),
                    (
                        terminal_psi::ArrayExtent::Literal(length),
                        Some(ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(
                            value,
                        ))),
                    ) => u128::from(*length) == *value,
                    _ => false,
                }
            } else {
                false
            }
        })
    }

    /// Whether a value of this type lends observation only: a shared
    /// reference, or a shared view of bytes or elements.
    pub(in crate::read) fn observes_only(
        &self,
        id: MachineId,
        value_type: Option<ValueType>,
    ) -> Checked<bool> {
        use crate::StorageShape;
        use terminal_psi::{ByteSequenceCarrier, StructuralAccess};
        let Some(ValueType::Record(row, _, _)) = value_type else {
            return Ok(false);
        };
        Ok(matches!(
            self.data_type(id, row)?.shape,
            StorageShape::Reference {
                access: StructuralAccess::SharedBorrow,
                ..
            } | StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }) | StorageShape::ElementView {
                access: Some(StructuralAccess::SharedBorrow),
                ..
            }
        ))
    }

    /// The argument for a borrowed formal: `@place` or `@mutable place`, or a
    /// borrowed formal of this machine named whole, which lends its
    /// referent on (a reborrow). The place is a slot or a field path
    /// beneath one. ownership.md, "Owned local mutability": "modifying an
    /// established ordinary local's owned storage requires a `mutable` binding.
    /// This covers ... formation of `@mutable` or `@write` loans to those
    /// places. A callee cannot grant writable access that the caller's place
    /// lacks."
    pub(in crate::read) fn lent(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        argument: ExpressionHandle,
        formal: &crate::body::Borrowed,
        expected: ValueType,
    ) -> Checked<(Expression, String)> {
        self.lent_from(id, slots, argument, None, formal, expected)
    }

    /// `lent`, where an explicit borrow `argument` lends `beneath` in place
    /// of its own target: `@(text as +D)` lends `text`, and the caller
    /// qualifies the reference it forms (`borrow_value`).
    pub(in crate::read) fn lent_from(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        argument: ExpressionHandle,
        beneath: Option<ExpressionHandle>,
        formal: &crate::body::Borrowed,
        expected: ValueType,
    ) -> Checked<(Expression, String)> {
        let unserved = |what| Err(refuse_at(id, Unserved::Call(what)));
        let source = SourceOrigin::of(self.typed.expression_table.source_span(argument));
        if formal.referent == crate::body::BorrowedReferent::Slice
            && let Some(view) = self.borrowed_array_range(
                id,
                slots,
                argument,
                expected,
                source,
                Some(formal.access),
            )?
        {
            return Ok((
                Expression {
                    call_context: None,
                    result: view.result,
                    kind: ExpressionKind::Borrow {
                        access: formal.access,
                        place: Box::new(view),
                        home: None,
                    },
                    source,
                },
                self.typed.expression_table.display_name(argument),
            ));
        }
        let node = self.node(id, argument)?;
        if matches!(node, ExpressionNode::String(_)) && formal.access != ReferenceAccess::Shared {
            return unserved("byte literal cannot lend mutable storage");
        }
        // Evaluate the supplied value once. A reference descriptor carries
        // the permission to cross into its backing, whether it came from a
        // binding, a field or another helper call. A shared parameter can
        // also lend an owned place of the declared referent type.
        let (operand, access, explicit) = match node {
            ExpressionNode::Borrow(borrow) => {
                (beneath.unwrap_or(borrow.target), borrow.access, true)
            }
            _ => (argument, formal.access, false),
        };
        if explicit {
            self.require_borrow_layers(id, argument, expected, source)?;
        }
        // A nested borrowed parameter lends a slot whose contents are themselves
        // a reference. Forwarding an existing loan crosses its outer layer once.
        let forwards_slot = !explicit
            && formal.referent == crate::body::BorrowedReferent::Value
            && self.reference_referent(id, expected)?.is_some()
            && !matches!(self.node(id, operand)?, ExpressionNode::Cast(cast) if cast.form.is_recast());
        // A recast forms its written reference presentation over the same
        // captured storage. Its source still runs once and keeps its type.
        let (mut place, presentation) = match self.node(id, operand)? {
            // `view as @[T]` given to a slice formal is the re-view of an
            // existing view; it passes on like any other view value.
            ExpressionNode::Cast(cast)
                if cast.form.is_recast()
                    && formal.referent == crate::body::BorrowedReferent::Slice
                    && !explicit =>
            {
                (self.expression(id, slots, operand, Some(expected))?, None)
            }
            ExpressionNode::Cast(cast) if cast.form.is_recast() => {
                if !matches!(access, ReferenceAccess::Shared | ReferenceAccess::Mutable)
                    || cast.form.recast_access() != Some(access)
                {
                    return unserved(
                        "exclusive storage view without establishment and handback evidence",
                    );
                }
                let presentation = self.value_type(id, cast.target_type)?;
                let qualification = presentation.qualification();
                if cast.domain != numerics::arithmetic::ArithmeticDomain::Exact
                    || qualification.policy.is_some()
                {
                    return unserved("storage view with an arithmetic policy");
                }
                if cast.semantic_domain_symbol.is_valid() || !cast.semantic_domain.is_empty() {
                    let selected = crate::body::DomainInstance {
                        declaration: cast.semantic_domain_symbol,
                        identity: cast.semantic_domain_id,
                    };
                    if !qualification.domains.contains(selected) {
                        return unserved("storage view target lost its selected domain");
                    }
                }
                if !self.same_type(Some(presentation), expected) {
                    return unserved("storage view target differs from its borrowed destination");
                }
                if cast.result_type.is_valid()
                    && self.value_type(id, cast.result_type)? != presentation
                {
                    return unserved("storage view has another retained result type");
                }
                (
                    self.expression(id, slots, cast.value, None)?,
                    Some(presentation),
                )
            }
            _ if forwards_slot => {
                let place = self.referenced_place(id, slots, operand, source)?.ok_or_else(||
                    crate::reject(id, source, "a borrowed parameter needs an existing reference or an explicit loan of a place"))?;
                (place, None)
            }
            _ => {
                let retain_descriptor = if explicit {
                    self.reference_referent(id, expected)?.is_some()
                } else {
                    formal.access == ReferenceAccess::Shared && self.is_borrowed_view(expected)
                };
                let place = self.place(
                    id,
                    slots,
                    operand,
                    retain_descriptor.then_some(expected),
                    if access == ReferenceAccess::Shared {
                        Access::Borrow
                    } else {
                        Access::Write
                    },
                )?;
                (place, None)
            }
        };
        // A write-only loan cannot supply observation to its callee, even
        // when the caller's own source place holds stronger access.
        if explicit
            && access == ReferenceAccess::WriteOnly
            && formal.access != ReferenceAccess::WriteOnly
        {
            return Err(crate::reject(
                id,
                source,
                "the caller lends write-only access to this argument and its parameter requires \
                 readable access: a callee cannot read through a write-only loan",
            ));
        }
        // ownership.md, "Borrows and aliases": `@T` grants "Shared
        // observation under its loan contract", and "A callee cannot grant
        // writable access that the caller's place lacks." So an argument
        // that lends observation only is wrong for a formal that writes, in
        // every program: an explicit `@place`, or a value that is itself a
        // shared reference or a shared view.
        if formal.access != ReferenceAccess::Shared
            && if explicit {
                access == ReferenceAccess::Shared
            } else {
                self.observes_only(id, place.result)?
            }
        {
            return Err(crate::reject(
                id,
                source,
                "the caller lends only immutable access to this argument and its parameter \
                 writes through it: a callee cannot grant writable access that the caller's \
                 place lacks",
            ));
        }
        // loans.md, "Reborrow lineage and access": a Mutable parent may
        // form a Shared child, "Freeze mutation until the complete shared
        // cohort ends; restore once." So `@mutable place` given to a `@T`
        // parameter is the exclusive loan the program wrote, lent on for
        // observation: the place must admit that exclusive loan (every
        // check below is made at the written access), and the callee
        // receives a shared child of that formation. Both loans remain in
        // the lowered form, so the checker judges the actual formation and
        // its complete descendant lifetime against existing cohorts.
        let attenuated = explicit
            && access == ReferenceAccess::Mutable
            && formal.access == ReferenceAccess::Shared;
        if !access.forms(formal.access) {
            return unserved("borrow whose access differs from its formal's");
        }
        // An existing view already carries its backing; an owned array still
        // needs an explicit loan. Test the actual value, not the expected view.
        if formal.referent == crate::body::BorrowedReferent::Slice
            && !explicit
            && place
                .result
                .is_some_and(|actual| self.is_borrowed_view(actual))
        {
            return Ok((
                Expression {
                    call_context: None,
                    result: place.result,
                    kind: ExpressionKind::Borrow {
                        access: formal.access,
                        place: Box::new(place),
                        home: None,
                    },
                    source,
                },
                self.typed.expression_table.display_name(argument),
            ));
        }
        // An explicit borrow can lend the reference slot itself. Keep that
        // layer when the formal's referent is the stored reference type.
        if let Some(value_type) = place.result
            && let Some((referent, _)) = self.reference_referent(id, value_type)?
            && !forwards_slot
            && (!explicit || !self.same_type(Some(value_type), expected))
        {
            place = Expression {
                call_context: None,
                source: place.source,
                kind: ExpressionKind::Referent(Box::new(place)),
                result: Some(referent),
            };
        }
        if let Some(presentation) = presentation {
            let Some(backing) = place.result else {
                return unserved("storage view without a referent");
            };
            let actual = backing.qualification();
            let shown = presentation.qualification();
            if !actual.is_none() || !shown.is_none() {
                if !self.same_type(backing.qualified(shown), presentation)
                    || actual.policy != shown.policy
                    || !shown.domains.is_subset_of(&actual.domains)
                {
                    return unserved(if access == ReferenceAccess::Shared {
                        "shared storage view requires an established domain on the same carrier"
                    } else {
                        "exclusive storage view without establishment and handback evidence"
                    });
                }
                // A weaker loan can forget displayed domains on the same
                // carrier. Retain every access or custody obligation of the
                // original place across the call; exclusive handback of the
                // dropped domains is checked against the callee's contract.
                for domain in actual
                    .domains
                    .members()
                    .filter(|d| !shown.domains.contains(*d))
                {
                    self.domain_removal(id, domain, backing, source)?;
                }
            } else if access != ReferenceAccess::Shared {
                return unserved(
                    "exclusive storage view without establishment and handback evidence",
                );
            } else {
                self.representation_read_authorized(id, &place)?;
            }
        }
        let crossed = self.reference_place_access(id, slots, &place, access)?;
        let root = crate::read::storage_path::root(id, &place, &self.captures)?;
        let slot = match root.kind {
            ExpressionKind::Slot(slot) => Some(slot),
            _ => None,
        };
        if !crossed {
            if let Some(slot) = slot {
                let lender = &slots[slot];
                if !explicit
                    && lender.borrowed.is_none()
                    && !(formal.access == ReferenceAccess::Shared
                        && formal.referent == crate::body::BorrowedReferent::Value
                        && self.same_type(place.result, expected))
                {
                    if formal.referent == crate::body::BorrowedReferent::Slice
                        && let Some(actual) = place.result
                        && let Some(rejection) = self.fixed_array_slice_rejection(
                            id,
                            place.source,
                            expected,
                            actual,
                            Some(formal.access),
                        )
                    {
                        return Err(rejection);
                    }
                    return unserved("argument for a borrowed formal that is not a borrow");
                }
                if access.is_exclusive() && lender.borrowed.is_none() && !lender.assignable {
                    return unserved("exclusive loan of an immutable binding");
                }
            } else if !(explicit && matches!(root.kind, ExpressionKind::OwnedTemporary { .. })) {
                // A reference produced here (including the inner @ in @@x) has
                // its own descriptor. Borrowing that complete value gives it
                // an invocation-owned home, with the normal temporary lifetime.
                if !explicit
                    || !std::ptr::eq(root, &place)
                    || self.reference_referent(id, expected)?.is_none()
                    || !self.same_type(place.result, expected)
                {
                    return unserved("borrow of a value that is not a place");
                }
                place = Expression {
                    call_context: None,
                    source: place.source,
                    result: place.result,
                    kind: ExpressionKind::OwnedTemporary {
                        occurrence: operand,
                        value: Box::new(place),
                        scalar_home: None,
                    },
                };
            }
        }
        let lender_text = self.typed.expression_table.display_name(argument);
        // An exclusive loan of a field hands its holder a write inside
        // every value the path goes through.
        if access != ReferenceAccess::Shared {
            self.written_through(id, &place)?;
        }
        // A scalar local that is an SSA value here gets a home for the loan;
        // its type identity comes from the actual lender. A representation
        // view must not give the backing the destination's different type.
        // A reference formal's referent is never policy-qualified
        // (`formal`), and the place a loan lends has the referent's type.
        if place.result.and_then(ValueType::policy).is_some() {
            return unserved("loan of a policy-qualified integer");
        }
        let mut home = match (&place.kind, slot.and_then(|slot| slots.get(slot))) {
            (ExpressionKind::Slot(_), Some(lender))
                if matches!(lender.value_type, ValueType::Scalar(_, Qualification::NONE))
                    && !lender.homed =>
            {
                let scalar = lender.value_type.scalar().ok_or_else(|| {
                    refuse_at(id, Unserved::Typing("scalar lender without its carrier"))
                })?;
                let storage = self.plain_scalar_storage(id, scalar)?;
                Some(self.data_type(id, storage)?.identity.clone())
            }
            _ => None,
        };
        let weaker_view = presentation.filter(|shown| {
            place
                .result
                .is_some_and(|backing| backing.qualification() != shown.qualification())
        });
        if attenuated || weaker_view.is_some() {
            let reference = self
                .typed
                .expression_table
                .constructed_value_type_reference(argument);
            if !self
                .typed
                .type_reference_table
                .contains_type_reference(reference)
            {
                return unserved("loan formation without its retained reference type");
            }
            let formed = self.local_type(id, reference)?;
            let Some((referent, reference_access)) = self.reference_referent(id, formed)? else {
                return unserved("loan formation without its actual reference type");
            };
            let Some(backing) = place.result else {
                return unserved("loan formation without its backing");
            };
            let backing_qualification = backing.qualification();
            let formed = if weaker_view.is_some() {
                let expected_access = crate::lower::places::borrowed_access(access);
                if reference_access != expected_access
                    || !self.same_type(referent.qualified(backing_qualification), backing)
                {
                    return unserved("storage view changes its captured referent type or access");
                }
                formed.qualified(backing_qualification).ok_or_else(|| {
                    refuse_at(id, Unserved::Call("storage view without its backing type"))
                })?
            } else {
                if reference_access != StructuralAccess::MutableBorrow
                    || !self.same_type(Some(backing), referent)
                {
                    return unserved("exclusive formation changes its captured referent type");
                }
                formed
            };
            let result = place.result;
            let value = Expression {
                call_context: None,
                result,
                kind: ExpressionKind::Borrow {
                    access,
                    place: Box::new(place),
                    home: home.take(),
                },
                source,
            };
            let parent = self.finish_reference_value(id, slots, value, formed, source)?;
            // Erase facts on a shared descriptor. The successor then lends its
            // referent, while the original place keeps its full memberships.
            let (parent, result) = if let Some(shown) = weaker_view {
                (
                    Expression {
                        call_context: None,
                        result: parent
                            .result
                            .and_then(|ty| ty.qualified(shown.qualification())),
                        kind: ExpressionKind::Requalify(Box::new(parent)),
                        source,
                    },
                    Some(shown),
                )
            } else {
                (parent, result)
            };
            place = Expression {
                call_context: None,
                result,
                kind: ExpressionKind::Referent(Box::new(parent)),
                source,
            };
        }
        Ok((
            Expression {
                call_context: None,
                result: presentation.or(place.result),
                kind: ExpressionKind::Borrow {
                    access: formal.access,
                    place: Box::new(place),
                    home,
                },
                source,
            },
            lender_text,
        ))
    }

    /// A slice lend presents the backing with the formal's access. The
    /// captured place and its producer retain the actual descriptor type and
    /// loan. Other geometry still requires exact correspondence.
    pub(in crate::read) fn borrowed_argument_type(
        &mut self,
        machine: MachineId,
        slots: &[Slot],
        lent: &Expression,
        expected: ValueType,
        formal: &crate::body::Borrowed,
    ) -> Checked<Option<ValueType>> {
        use crate::StorageShape;
        use terminal_psi::{ByteSequenceCarrier, StructuralAccess};

        let actual = lent.result;
        let (
            Some(ValueType::Record(actual_row, qualification, regions)),
            ValueType::Record(expected_row, _, _),
        ) = (actual, expected)
        else {
            return Ok(actual);
        };
        let (actual_access, expected_access) = match (
            &self.data_type(machine, actual_row)?.shape,
            &self.data_type(machine, expected_row)?.shape,
        ) {
            (
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: actual }),
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: expected }),
            ) => (*actual, *expected),
            (
                StorageShape::ElementView {
                    element: left,
                    qualification: left_qualification,
                    access: actual,
                },
                StorageShape::ElementView {
                    element: right,
                    qualification: right_qualification,
                    access: expected,
                },
            ) if left == right && left_qualification == right_qualification => (*actual, *expected),
            _ => return Ok(actual),
        };
        let lends_mutable_backing = formal.referent == crate::body::BorrowedReferent::Slice
            && formal.access == ReferenceAccess::Mutable
            && expected_access.is_none()
            && actual_access == Some(StructuralAccess::MutableBorrow);
        let lends_for_observation = formal.access == ReferenceAccess::Shared
            && matches!(actual_access, None | Some(StructuralAccess::MutableBorrow))
            && expected_access == Some(StructuralAccess::SharedBorrow);
        // A shared loan of the direct formal may observe its descriptor.
        // Only that formal supplies the inner mutable access it describes.
        let observes_mutable_formal = formal.access == ReferenceAccess::Shared
            && actual_access.is_none()
            && expected_access == Some(StructuralAccess::MutableBorrow)
            && matches!(
                &lent.kind,
                ExpressionKind::Borrow { place, .. }
                    if matches!(place.kind, ExpressionKind::Slot(slot)
                        if slots.get(slot).and_then(|slot| slot.borrowed) == Some(ReferenceAccess::Mutable))
            );
        if !lends_mutable_backing && !lends_for_observation && !observes_mutable_formal {
            return Ok(actual);
        }
        let presented = ValueType::Record(expected_row, qualification, regions);
        Ok(if self.same_type(Some(presented), expected) {
            Some(presented)
        } else {
            actual
        })
    }
}

/// Arguments run left to right, but this lowering forms loans together at
/// the call. An argument read or newly evaluated selector that touches
/// storage this call lends is refused, including reads before the loan,
/// until loan timing is represented.
///
/// Storage is judged by field path, not by root (AGENTS.md rule 3), with
/// the checker's own relation (`place_paths::may_overlap`, which
/// `places::overlap` uses): two different fields of one record are disjoint, and every
/// other pair of paths below one root may share storage. So `fs.a` does not
/// touch a loan of `fs.b`, but does touch a loan of `fs` or of `fs.a.c`.
/// An index selects a runtime element, so a path stops at its first index.
///
/// A shared loan only forbids changing the lent storage (ownership.md,
/// "Borrows and aliases": "Shared loans may duplicate or reborrow, while
/// exclusive loans must not overlap incompatibly"). A read beside it is
/// harmless, and so is a nested call's shared loan of the same storage
/// (`f(g(@a), @a)`). A mutable loan conflicts with any use of overlapping
/// storage, and so does a whole non-scalar slot that is not a shared
/// reference, because using it moves or reborrows its value.
///
/// A place that holds a byte view lends none of its binding's storage: the
/// callee is given the view, whose bytes are elsewhere. lifetimes.md: "The
/// result carries loans into the original backing, not a borrow of the
/// caller's private carrier storage." `holds_view` says which places do;
/// `shared_reference` says which slots hold shared references, and
/// `field_identity` names the field a record type has at a position.
fn lent_storage_is_untouched<'a>(
    id: MachineId,
    arguments: &'a [Expression],
    captures: &'a [(
        arena::Handle<crate::source_state::expression::CompletedValueCapture>,
        Expression,
    )],
    holds_view: impl Fn(&Expression) -> bool,
    shared_reference: impl Fn(usize) -> bool,
    field_identity: impl Fn(ValueType, usize) -> Option<StructuralFieldId>,
) -> Checked<()> {
    let mut captures: Vec<_> = captures
        .iter()
        .map(|(capture, subject)| (*capture, subject))
        .collect();
    let mut lent = Vec::new();
    for argument in arguments {
        if let ExpressionKind::Borrow { place, access, .. } = &argument.kind
            && !holds_view(place)
            && let Some((slot, path)) = place_path(id, place, &captures, &field_identity)?
        {
            lent.push(Lent {
                slot,
                path,
                mutable: *access != ReferenceAccess::Shared,
            });
        }
    }
    if lent.is_empty() {
        return Ok(());
    }
    let touches = Touches {
        id,
        lent: &lent,
        shared_reference: &shared_reference,
        field_identity: &field_identity,
    };
    for argument in arguments {
        if let ExpressionKind::Borrow { place, .. } = &argument.kind {
            if touches.selectors(place, &mut captures)? {
                return Err(refuse_at(
                    id,
                    Unserved::Call("loan selector that names storage another argument lends"),
                ));
            }
        } else if touches.expression(argument, false, &mut captures)? {
            return Err(refuse_at(
                id,
                Unserved::Call("argument that names storage another argument lends"),
            ));
        }
    }
    Ok(())
}

type SavedSubjects<'a> = Vec<(
    arena::Handle<crate::source_state::expression::CompletedValueCapture>,
    &'a Expression,
)>;

/// A lent place: its root slot and the storage path below it. Crossing a
/// reference adds no segment: whether a path spells `Referent` depends on how
/// it was formed, and leaving it out only merges paths, never separates them.
/// A path stops at its first index or case payload, so it covers the whole
/// collection or sum: case payloads overlay one another.
struct Lent {
    slot: usize,
    path: Vec<Segment>,
    mutable: bool,
}

/// The root slot and static path a place names, without evaluating any
/// selector. `None` when the place is not rooted in a slot.
fn place_path<'a>(
    id: MachineId,
    place: &'a Expression,
    captures: &[(
        arena::Handle<crate::source_state::expression::CompletedValueCapture>,
        &'a Expression,
    )],
    field_identity: &dyn Fn(ValueType, usize) -> Option<StructuralFieldId>,
) -> Checked<Option<(usize, Vec<Segment>)>> {
    let mut resolved = crate::read::storage_path::Captures::new(id, captures);
    let mut steps = Vec::new();
    let root = crate::read::storage_path::walk(
        place,
        |capture| resolved.resolve(capture),
        |projection, _| {
            match &projection.kind {
                ExpressionKind::Field { base, field } => steps.push(
                    base.result
                        .and_then(|record| field_identity(record, *field))
                        .map(Segment::Field),
                ),
                ExpressionKind::Payload { .. }
                | ExpressionKind::Index { .. }
                | ExpressionKind::ByteElement { .. } => steps.push(None),
                _ => {}
            }
            Ok(())
        },
    )?;
    let ExpressionKind::Slot(slot) = root.kind else {
        return Ok(None);
    };
    steps.reverse();
    let path = steps.into_iter().map_while(|step| step).collect();
    Ok(Some((slot, path)))
}

struct Touches<'l> {
    id: MachineId,
    lent: &'l [Lent],
    shared_reference: &'l dyn Fn(usize) -> bool,
    field_identity: &'l dyn Fn(ValueType, usize) -> Option<StructuralFieldId>,
}

impl Touches<'_> {
    /// Whether using the storage at `slot` and `path` conflicts with a loan,
    /// by the one storage-path relation the checker also uses.
    /// `changes` marks a use that may change, move or mutably reborrow it.
    fn conflicts(&self, slot: usize, path: &[Segment], changes: bool) -> bool {
        self.lent.iter().any(|lent| {
            lent.slot == slot
                && (lent.mutable || changes)
                && terminal_semantics::storage::place_paths::may_overlap(&lent.path, path)
        })
    }

    /// A saved subject's selectors are captured, so they do not evaluate
    /// again. New index operands still run while earlier argument loans
    /// are live.
    fn selectors<'a>(
        &self,
        place: &'a Expression,
        captures: &mut SavedSubjects<'a>,
    ) -> Checked<bool> {
        match &place.kind {
            ExpressionKind::Index { base, index }
            | ExpressionKind::ByteElement { base, index, .. } => {
                Ok(self.selectors(base, captures)? || self.expression(index, false, captures)?)
            }
            ExpressionKind::Field { base, .. }
            | ExpressionKind::Payload { base, .. }
            | ExpressionKind::Referent(base) => self.selectors(base, captures),
            ExpressionKind::SavedSubject(_) => {
                root_slot(self.id, place, captures)?;
                Ok(false)
            }
            _ => Ok(false),
        }
    }

    /// A place touches the storage its path names; its new selectors and
    /// any root that is not a slot are evaluated expressions. A saved
    /// subject still uses its captured backing, but not its old selector.
    /// `lent_shared` marks a place a nested call borrows shared
    /// (`f(g(@items), @items)`): that loan reborrows the storage and moves
    /// no value, so it conflicts only with a mutable loan.
    fn place<'a>(
        &self,
        place: &'a Expression,
        changes: bool,
        lent_shared: bool,
        captures: &mut SavedSubjects<'a>,
    ) -> Checked<bool> {
        let mut root = place;
        loop {
            match &root.kind {
                ExpressionKind::Index { base, index }
                | ExpressionKind::ByteElement { base, index, .. } => {
                    if self.expression(index, false, captures)? {
                        return Ok(true);
                    }
                    root = base;
                }
                ExpressionKind::Field { base, .. }
                | ExpressionKind::Payload { base, .. }
                | ExpressionKind::Referent(base) => root = base,
                _ => break,
            }
        }
        if !matches!(
            root.kind,
            ExpressionKind::Slot(_) | ExpressionKind::SavedSubject(_)
        ) {
            return self.expression(root, changes, captures);
        }
        let Some((slot, path)) = place_path(self.id, place, captures, self.field_identity)? else {
            return Ok(false);
        };
        // Using a whole slot moves or reborrows its value unless it is a
        // scalar copy, a shared reference or lent shared.
        let whole = !lent_shared
            && matches!(place.kind, ExpressionKind::Slot(_))
            && place.result.and_then(ValueType::scalar).is_none()
            && !(self.shared_reference)(slot);
        Ok(self.conflicts(slot, &path, changes || whole))
    }

    fn expression<'a>(
        &self,
        expression: &'a Expression,
        changes: bool,
        captures: &mut SavedSubjects<'a>,
    ) -> Checked<bool> {
        match &expression.kind {
            ExpressionKind::TheoremApplication { .. } | ExpressionKind::Applied { .. } => Ok(false),
            ExpressionKind::Atomic(operation) => {
                for operand in operation.inputs() {
                    if self.expression(operand, false, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::RegisterAccess { inputs, .. } => {
                for input in inputs {
                    if self.expression(input, false, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::DescriptorControl(operation) => {
                for (input, mutates) in operation.inputs() {
                    if self.expression(input, mutates, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::Slot(_)
            | ExpressionKind::SavedSubject(_)
            | ExpressionKind::Field { .. }
            | ExpressionKind::Payload { .. }
            | ExpressionKind::Index { .. }
            | ExpressionKind::ByteElement { .. }
            | ExpressionKind::Referent(_) => self.place(expression, changes, false, captures),
            ExpressionKind::Integer(_)
            | ExpressionKind::WideInteger(_)
            | ExpressionKind::Float(_)
            | ExpressionKind::ErasedApplication(_)
            | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::ByteLiteral(_)
            | ExpressionKind::MachineValue { .. }
            | ExpressionKind::Zero
            | ExpressionKind::Boolean(_) => Ok(false),
            ExpressionKind::OwnedTemporary { value: operand, .. }
            | ExpressionKind::Not(operand)
            | ExpressionKind::NativeBorrow { operand, .. }
            | ExpressionKind::BitwiseNot(operand)
            | ExpressionKind::Cast(operand)
            | ExpressionKind::Requalify(operand)
            | ExpressionKind::Establish { operand, .. }
            | ExpressionKind::RequireValueIndices { operand, .. }
            | ExpressionKind::CollectionView { base: operand, .. }
            | ExpressionKind::CollectionFixedArray { base: operand, .. }
            | ExpressionKind::StorageLocation { place: operand, .. }
            | ExpressionKind::CollectionMeasure { base: operand, .. }
            | ExpressionKind::ByteSequencePredicate { base: operand, .. }
            | ExpressionKind::IsCase {
                subject: operand, ..
            } => self.expression(operand, changes, captures),
            ExpressionKind::Borrow { place, access, .. }
            | ExpressionKind::EstablishAccessReference { place, access, .. }
                if !changes && *access == ReferenceAccess::Shared =>
            {
                self.place(place, false, true, captures)
            }
            ExpressionKind::Borrow { place, access, .. }
            | ExpressionKind::EstablishAccessReference { place, access, .. } => self.expression(
                place,
                changes || *access != ReferenceAccess::Shared,
                captures,
            ),
            ExpressionKind::PackedInteger {
                operands: elements, ..
            }
            | ExpressionKind::Array { elements } => {
                for element in elements {
                    if self.expression(element, changes, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::CollectionSubslice { base, start, end } => {
                if self.expression(base, changes, captures)? {
                    return Ok(true);
                }
                for operand in start.iter().chain(end.iter()) {
                    if self.expression(operand, false, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
                for (_, operand) in fields {
                    if self.expression(operand, changes, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ExpressionKind::Block { .. } => Ok(!self.lent.is_empty()),
            ExpressionKind::Match {
                subjects,
                arms,
                default,
            } => {
                for operand in subjects {
                    if self.expression(&operand.value, changes, captures)? {
                        return Ok(true);
                    }
                }
                let outer = captures.len();
                captures.extend(
                    subjects
                        .iter()
                        .map(|operand| (operand.capture, &operand.value)),
                );
                let result = (|| {
                    for (selector, arm) in arms {
                        if let Some(pattern) = selector.test()
                            && self.expression(pattern, false, captures)?
                        {
                            return Ok(true);
                        }
                        if self.expression(arm, changes, captures)? {
                            return Ok(true);
                        }
                    }
                    match default {
                        Some(arm) => self.expression(arm, changes, captures),
                        None => Ok(false),
                    }
                })();
                captures.truncate(outer);
                result
            }
            ExpressionKind::TestMembership {
                subject: left,
                predicate: right,
                ..
            }
            | ExpressionKind::Strict { left, right, .. }
            | ExpressionKind::ShortCircuit { left, right, .. } => Ok(self
                .expression(left, false, captures)?
                || self.expression(right, false, captures)?),
            ExpressionKind::Call {
                callee, arguments, ..
            } => {
                if let Some(operand) = callee.operand()
                    && self.expression(operand, false, captures)?
                {
                    return Ok(true);
                }
                for argument in arguments {
                    if self.expression(argument, false, captures)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
    }
}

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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Unpositioned;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};

    #[test]
    fn copied_call_bindings_keep_their_exact_authored_state() {
        use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
        use crate::declaration_selection::AuthoredDeclarationSelectionKind;
        use crate::declaration_selection::ResolvedAuthoredCallBinding;
        use crate::source_state::{MachineSpecialization, machine::Machine, state::State};
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::SymbolNameRef;
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = builder.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("source")),
                (SymbolKind::Machine, SymbolNameRef::Static("foreign")),
            ],
        );
        let source = declarations.handle_at(0);
        let foreign = declarations.handle_at(1);
        let source_state = builder
            .insert_children(source, [(SymbolKind::State, SymbolNameRef::Static("run"))])
            .handle_at(0);
        let foreign_state = builder
            .insert_children(foreign, [(SymbolKind::State, SymbolNameRef::Static("run"))])
            .handle_at(0);
        let mut typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let instance =
            typed
                .symbols
                .insert_generated_root_from(source, SymbolKind::Machine, "instance");
        let state = typed
            .symbols
            .insert_generated_children_from(instance, [(source_state, SymbolKind::State, "run")])
            .handle_at(0);
        for (symbol, state) in [
            (source, source_state),
            (foreign, foreign_state),
            (instance, state),
        ] {
            let states = typed.machine_states.insert_many([State {
                symbol: state,
                ..Default::default()
            }]);
            typed.push_machine(Machine {
                symbol,
                states,
                ..Default::default()
            });
        }
        let row = MachineSpecialization {
            template: source,
            instance,
            states: typed.captured_machine_states.insert_many([
                crate::source_state::CapturedMachineState {
                    template: source_state,
                    instance: state,
                },
            ]),
            ..Default::default()
        };
        typed.machine_specializations.push(row.clone());
        let binding = ResolvedAuthoredCallBinding {
            selected: state,
            original: source_state,
        };
        let id = MachineId::new(1).unwrap();
        let mut selection = |symbol| {
            typed
                .record_resolved_authored_declaration_selection_once(
                    source_text::SourceSpan::default(),
                    AuthoredDeclarationSelectionExposure::PrivateImplementation,
                    AuthoredDeclarationSelectionKind::Call,
                    symbol,
                )
                .unwrap()
        };
        let ledger_names_machine = selection(source);
        let ledger_names_unrelated_entry = selection(foreign_state);
        assert!(
            Program::new(&typed, false)
                .direct_selection(id, state, Some(ledger_names_machine), None)
                .is_ok()
        );
        assert!(
            Program::new(&typed, false)
                .direct_selection(id, state, Some(ledger_names_unrelated_entry), None)
                .is_err()
        );
        assert!(
            Program::new(&typed, false)
                .direct_selection(id, state, None, Some(binding))
                .is_ok()
        );
        assert!(
            Program::new(&typed, false)
                .direct_selection(
                    id,
                    instance,
                    None,
                    Some(ResolvedAuthoredCallBinding {
                        selected: instance,
                        original: source
                    })
                )
                .is_ok()
        );
        assert!(
            Program::new(&typed, false)
                .direct_selection(
                    id,
                    state,
                    None,
                    Some(ResolvedAuthoredCallBinding {
                        original: foreign_state,
                        ..binding
                    })
                )
                .is_err()
        );
        assert!(
            Program::new(&typed, false)
                .direct_selection(
                    id,
                    state,
                    None,
                    Some(ResolvedAuthoredCallBinding {
                        original: SymbolHandle::invalid(),
                        ..binding
                    })
                )
                .is_err()
        );
        typed
            .machine_specializations
            .edit(|rows| rows[0].template = foreign);
        assert!(
            Program::new(&typed, false)
                .direct_selection(id, state, None, Some(binding))
                .is_err()
        );
        typed
            .machine_specializations
            .edit(|rows| rows[0] = row.clone());
        typed
            .machine_specializations
            .edit(|rows| rows[0].states = Default::default());
        assert!(
            Program::new(&typed, false)
                .direct_selection(id, state, Some(ledger_names_machine), None)
                .is_err()
        );
        assert!(
            Program::new(&typed, false)
                .direct_selection(id, state, None, Some(binding))
                .is_err(),
            "a machine receipt alone does not establish its entry correspondence"
        );
        typed
            .machine_specializations
            .edit(|rows| rows[0] = row.clone());
        typed.machine_specializations.push(row);
        assert!(
            Program::new(&typed, false)
                .direct_selection(id, state, None, Some(binding))
                .is_err()
        );
        typed.machine_specializations.clear();
        assert!(
            Program::new(&typed, false)
                .direct_selection(id, state, None, Some(binding))
                .is_err(),
            "generated_from is insufficient without the actual application"
        );
    }

    #[test]
    fn saved_subject_reads_keep_loan_provenance_without_replaying_selectors() {
        let id = MachineId::new(1).unwrap();
        let mut typed = crate::source_state::TypedTrees::default();
        let marker = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let capture = typed.expression_table.insert_match_subject(marker);
        let foreign = typed.expression_table.insert_match_subject(marker);
        let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
        let record = ValueType::record(StructuralTypeId::new(1).unwrap());
        let scalar = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        ));
        let slot = |slot| Expression {
            call_context: None,
            kind: ExpressionKind::Slot(slot),
            result: Some(if slot == 1 {
                scalar
            } else if slot == 0 {
                ValueType::record(StructuralTypeId::new(2).unwrap())
            } else {
                record
            }),
            source,
        };
        let saved = |capture| Expression {
            call_context: None,
            kind: ExpressionKind::SavedSubject(capture),
            result: Some(record),
            source,
        };
        let borrow = |place: Expression| {
            let result = place.result;
            Expression {
                call_context: None,
                kind: ExpressionKind::Borrow {
                    access: ReferenceAccess::Mutable,
                    place: Box::new(place),
                    home: None,
                },
                result,
                source,
            }
        };
        let payload = |capture| Expression {
            call_context: None,
            kind: ExpressionKind::Payload {
                base: Box::new(saved(capture)),
                case: 0,
                field: 0,
            },
            result: Some(scalar),
            source,
        };
        let captures = vec![(
            capture,
            Expression {
                call_context: None,
                kind: ExpressionKind::Index {
                    base: Box::new(slot(0)),
                    index: Box::new(slot(1)),
                },
                result: Some(record),
                source,
            },
        )];
        // The payload aliases the original array, but its selector was read
        // before the call. Lending that selector's slot must not replay it.
        let overlapping = lent_storage_is_untouched(
            id,
            &[borrow(slot(0)), payload(capture)],
            &captures,
            |_| false,
            |_| false,
            |_, _| None,
        )
        .unwrap_err();
        assert!(
            overlapping
                .detail
                .contains("argument that names storage another argument lends")
        );
        assert!(
            lent_storage_is_untouched(
                id,
                &[borrow(slot(1)), payload(capture)],
                &captures,
                |_| false,
                |_| false,
                |_, _| None
            )
            .is_ok()
        );
        assert!(
            lent_storage_is_untouched(
                id,
                &[borrow(slot(2)), payload(capture)],
                &captures,
                |_| false,
                |_| false,
                |_, _| None
            )
            .is_ok()
        );
        let refused = lent_storage_is_untouched(
            id,
            &[borrow(slot(0)), payload(foreign)],
            &captures,
            |_| false,
            |_| false,
            |_, _| None,
        )
        .unwrap_err();
        assert!(refused.detail.contains("outside its match capture"));
        assert!(
            lent_storage_is_untouched(
                id,
                &[borrow(saved(capture)), payload(capture)],
                &captures,
                |_| false,
                |_| false,
                |_, _| None
            )
            .is_err()
        );
        assert!(
            lent_storage_is_untouched(
                id,
                &[borrow(slot(2)), payload(capture)],
                &[(capture, saved(capture))],
                |_| false,
                |_| false,
                |_, _| None
            )
            .is_err()
        );
    }

    /// AGENTS.md rule 3: a loan of one field leaves a sibling field usable,
    /// and a shared loan leaves its own storage readable.
    #[test]
    fn lent_storage_is_judged_by_field_path_and_access() {
        let id = MachineId::new(1).unwrap();
        let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
        let record = ValueType::record(StructuralTypeId::new(1).unwrap());
        let scalar = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        ));
        let root = || Expression {
            call_context: None,
            kind: ExpressionKind::Slot(0),
            result: Some(record),
            source,
        };
        let field = |field, result| Expression {
            call_context: None,
            kind: ExpressionKind::Field {
                base: Box::new(Expression {
                    call_context: None,
                    kind: ExpressionKind::Referent(Box::new(root())),
                    result: Some(record),
                    source,
                }),
                field,
            },
            result: Some(result),
            source,
        };
        let borrow = |access, place: Expression| Expression {
            call_context: None,
            result: place.result,
            kind: ExpressionKind::Borrow {
                access,
                place: Box::new(place),
                home: None,
            },
            source,
        };
        let check = |arguments: &[Expression], shared: bool| {
            lent_storage_is_untouched(
                id,
                arguments,
                &[],
                |_| false,
                |_| shared,
                |_, field| StructuralFieldId::new(u64::try_from(field).ok()? + 1),
            )
        };
        let mutable = || borrow(ReferenceAccess::Mutable, field(1, record));
        let shared = || borrow(ReferenceAccess::Shared, field(1, record));
        // `f(fs.fd, @mutable fs.buffer)`: distinct fields.
        assert!(check(&[field(0, scalar), mutable()], false).is_ok());
        // `f(fs.buffer.length, @mutable fs.buffer)`: inside the mutable loan.
        let inner = Expression {
            call_context: None,
            kind: ExpressionKind::Field {
                base: Box::new(field(1, record)),
                field: 0,
            },
            result: Some(scalar),
            source,
        };
        let refused = check(&[inner.clone(), mutable()], false).unwrap_err();
        assert!(
            refused
                .detail
                .contains("argument that names storage another argument lends")
        );
        // `f(fs, @mutable fs.buffer)`: the whole root contains the loan.
        assert!(check(&[root(), mutable()], true).is_err());
        // `f(fs.buffer.length, @fs.buffer)`: reading beside a shared loan.
        assert!(check(&[inner, shared()], false).is_ok());
        // `f(fs, @fs.buffer)`: a shared reference passed whole only reads;
        // an owned record passed whole moves the lent storage.
        assert!(check(&[root(), shared()], true).is_ok());
        assert!(check(&[root(), shared()], false).is_err());
        // A nested call's loan of the owned record: shared reborrows and
        // moves nothing, mutable may change the lent storage.
        let nested = |access| Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                callee: CallTarget::Machine(id),
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: Vec::new(),
                forwarded_binders: Vec::new(),
                proof_arguments: Vec::new(),
                arguments: vec![borrow(access, root())],
                designated: None,
            },
            result: Some(scalar),
            source,
        };
        // `f(g(@fs), @fs.buffer)` against `f(g(@mutable fs), @fs.buffer)`.
        assert!(check(&[nested(ReferenceAccess::Shared), shared()], false).is_ok());
        let refused = check(&[nested(ReferenceAccess::Mutable), shared()], false).unwrap_err();
        assert!(
            refused
                .detail
                .contains("argument that names storage another argument lends")
        );
        // `f(g(@fs), @mutable fs.buffer)`: a mutable loan forbids the read.
        assert!(check(&[nested(ReferenceAccess::Shared), mutable()], false).is_err());
    }
}
