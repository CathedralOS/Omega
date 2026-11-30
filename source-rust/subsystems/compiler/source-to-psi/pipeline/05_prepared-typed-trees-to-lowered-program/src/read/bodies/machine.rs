use crate::read::refuse_at;
/*
The machine family of the reader: which declarations are admitted (the subset
gate), their signatures and formals, and
the driver that reads one body statement by statement.
*/

use crate::body::Qualification;
use crate::publication::selection_questions::TransitionRead;
use crate::source_state::machine::{Machine, MachineBodyStatus, MachinePurpose};
use crate::source_state::signature::{SignatureContractKind, StateParameter, StateSignature};
use crate::source_state::state::State;
use crate::source_state::statement::StatementNode;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::{MachineId, ValueId};
use source_declarations::TerminationGuarantee;
use source_declarations::TerminationInterface;
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::{CrashPredicateTerm, CrashRouteGuard};

use crate::body::{
    ArmGuard, Body, BorrowedReferent, CrashCeiling, Expression, ExpressionKind, Signature,
    Statement, Target, Termination, ValueType,
};
use crate::canonical::{self, Repeated};
use crate::read::contracts::{ClauseScope, ResultTerm};
use crate::read::{LocalSummaryBodies, Program, Slot, crash_cause, span};
use crate::{Binder, MachineNames, SourceOrigin, Unserved};
use source_text::SourceSpan;

/// Where a conformance witness found the requirement contract it proves.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WitnessRequirement {
    /// The implementation's own row or the trait's declaration. Every call
    /// that selects the implementation proves this same contract.
    Declared,
    /// The selected call's closed trait application, read because the
    /// implementation owns no row and its trait has parameters.
    Selected,
}

/// A declared contract and a callback binder are different abstract targets,
/// even when they promise the same complete signature. Record-member targets
/// belong to their existing receiver/member account instead of this family.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::read) enum RequirementHeaderOrigin {
    Declared(SymbolHandle),
    AppliedService {
        requirement: SymbolHandle,
        receiver: (
            SymbolHandle,
            crate::source_state::type_identity::NormalizedTypeIdentity,
        ),
    },
    CallableParameter(SymbolHandle),
}

#[derive(Clone, Copy)]
pub(in crate::read) enum RequirementValues<'a> {
    Bound(&'a [semantic_vocabulary::ScalarTerm]),
    Rigid,
}

/// The refusal of an identity that holds no reserved machine row.
fn missing_row(id: MachineId) -> terminal_check_tables::Refusal {
    refuse_at(
        id,
        Unserved::Machine("machine identity has no reserved row"),
    )
}

/// A refusal of what `declaration` writes between `<` and `>`, by the rule
/// it broke and the declaration's name.
fn refuse_parameters(
    id: MachineId,
    what: &'static str,
    declaration: &str,
) -> terminal_check_tables::Refusal {
    let mut refusal = refuse_at(id, Unserved::Machine(what));
    refusal.detail = format!("{}: `{declaration}`", refusal.detail);
    refusal
}

/// The written type arguments select either the machine itself or its enclosing map.
pub(in crate::read) enum ApplicationTypes<'a> {
    Machine(Vec<ValueType>, Vec<(SymbolHandle, TypeReferenceHandle)>),
    SelectedMap(Option<&'a [TypeReferenceHandle]>),
}

impl<'t> Program<'t> {
    pub(crate) fn prepare_call_components(
        &mut self,
        bodies: &arena::IdTable<MachineId, Body>,
    ) -> Checked<crate::components::Components> {
        self.settle_callback_termination_signatures(bodies)?;
        crate::prepare_call_components(
            bodies,
            &mut self.signatures,
            &self.theorem_parameters,
            self.machine_rows
                .iter()
                .map(|(machine, row)| (machine, row.context.const_scope.as_slice())),
        )
    }

    fn boundary_conformer_call_refusal(
        &self,
        id: MachineId,
        machine: &Machine,
        requirement: SymbolHandle,
        formation: &str,
    ) -> terminal_check_tables::Refusal {
        let mut refusal = refuse_at(
            id,
            Unserved::Machine("a boundary conformer is callable only through its provider slot"),
        );
        let active = if self
            .typed
            .symbols
            .symbols()
            .nodes()
            .is_valid(self.lifetime_owner)
        {
            self.typed.symbols.display_path(self.lifetime_owner, "::")
        } else {
            "no active source declaration".to_owned()
        };
        refusal.detail.push_str(&format!(
            "; declaration `{}` ({:?}); requirement `{}`; {formation}; active source `{active}`; declared at {:?}",
            self.typed.symbols.display_path(machine.symbol, "::"),
            machine.symbol,
            self.typed.symbols.display_path(requirement, "::"),
            self.declared_at(machine.symbol),
        ));
        refusal
    }

    fn unapplied_map_body(&self, symbol: SymbolHandle) -> bool {
        self.typed
            .owned_conformance_realization(symbol)
            .is_some_and(|(owner, _)| {
                !owner.type_parameters.is_empty() || !owner.lifetime_parameters.is_empty()
            })
    }

    /// A universal body already knows which map supplies a lexical sibling.
    /// The sibling receives exactly the map binders present at this call.
    pub(in crate::read) fn shares_enclosing_map(
        &self,
        caller: MachineId,
        member: SymbolHandle,
    ) -> bool {
        self.rigid
            && self
                .symbols
                .get(caller)
                .and_then(|caller| self.typed.enclosing_source_conformance(*caller))
                .zip(self.typed.enclosing_source_conformance(member))
                .is_some_and(|(source, selected)| {
                    !source.type_parameters.is_empty() && source.symbol == selected.symbol
                })
    }

    pub(in crate::read) fn is_generic_template(&self, machine: &Machine) -> bool {
        crate::is_generic_template(self.typed, machine)
    }

    pub(in crate::read) fn generic_parameters(
        &self,
        id: MachineId,
        machine: &Machine,
    ) -> Checked<Vec<&'t crate::source_state::data::TypeParameter>> {
        let own = self.typed.machine_type_parameters(machine);
        let unserved = |what| refuse_at(id, Unserved::Machine(what));
        if own.is_empty() != machine.type_parameters.is_empty() {
            return Err(unserved("type parameter span"));
        }
        let Some(owner) = self.typed.enclosing_source_conformance(machine.symbol) else {
            return Ok(own.into_iter().collect());
        };
        let enclosing = self.typed.conformance_type_parameters(owner);
        if enclosing.is_empty() != owner.type_parameters.is_empty()
            || !owner.lifetime_parameters.is_empty()
            || enclosing.iter().any(|parameter| {
                !crate::read::type_parameters::can_check_implementation_parameter(
                    self.typed, parameter,
                )
            })
        {
            return Err(unserved(
                "generic map body needs its complete eligible telescope",
            ));
        }
        Ok(enclosing.into_iter().chain(own).collect())
    }

    fn generic_scope(
        &mut self,
        id: MachineId,
        machine: &'t Machine,
    ) -> Checked<Vec<(SymbolHandle, ValueType)>> {
        let parameters = self.generic_parameters(id, machine)?;
        if !self.mathematical {
            return Ok(crate::read::type_parameters::rigid_type_scope(parameters));
        }
        let named_law = self.in_named_law(machine);
        let mut scope = Vec::new();
        for parameter in parameters {
            use crate::source_state::data::TypeParameterKind;
            let carrier = match parameter.kind {
                TypeParameterKind::Type => true,
                TypeParameterKind::Value { type_reference } if named_law => self
                    .typed
                    .mathematical_sort_argument(type_reference)
                    .is_some(),
                _ => false,
            };
            if !carrier {
                continue;
            }
            let symbol = parameter.symbol;
            let position = self
                .mathematical_type_binders
                .iter()
                .position(|known| *known == symbol)
                .unwrap_or_else(|| {
                    let position = self.mathematical_type_binders.len();
                    self.mathematical_type_binders.push(symbol);
                    position
                });
            let rigid = u32::try_from(position).map_err(|_| {
                refuse_at(
                    id,
                    Unserved::Machine("too many mathematical type parameters"),
                )
            })?;
            scope.push((
                symbol,
                ValueType::Rigid(terminal_check_tables::values::RigidType(rigid)),
            ));
        }
        Ok(scope)
    }

    /// A helper with no written input requirement can use what every caller
    /// guarantees. A written `requires true` must still support every input.
    /// Its declaration marker survives when normalization removes the literal
    /// fact; an empty clause list alone cannot distinguish the two contracts.
    /// Every subject declaration is read; a callable used as a value or an
    /// unserved selection refuses the whole route. Only direct calls remain
    /// for those helpers. A reached dependency need not include every caller,
    /// so its helpers and static requirement implementations keep their envelope.
    pub(crate) fn private_input_contracts(
        &self,
        entry: Option<MachineId>,
        diagnostic: MachineId,
    ) -> Checked<Vec<MachineId>> {
        let mut private = Vec::new();
        let mut fixed = self.symbols.map(|_, _| false);
        for id in entry
            .iter()
            .chain(
                self.fixed_contracts
                    .iter()
                    .map(crate::read::FixedContract::machine),
            )
            .chain(&self.requirements)
            .chain(
                self.selections
                    .iter()
                    .map(|selection| &selection.implementation),
            )
        {
            *fixed.get_mut(*id).ok_or_else(|| {
                refuse_at(*id, Unserved::Machine("input boundary without a machine"))
            })? = true;
        }
        let mut subjects = self.symbols.map(|_, _| false);
        for &id in &self.subject_machines {
            *subjects.get_mut(id).ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Machine("verification subject without a machine"),
                )
            })? = true;
        }
        // A nested helper can be named only from its declaring machine's
        // scope. An unchecked dependency body can hide a caller there, so
        // mark every lexical scope that still contains a deferred body.
        let incomplete_scopes = &self.shared.incomplete_scopes;
        for (id, symbol) in self.symbols.iter() {
            if fixed.get(id) == Some(&true) {
                continue;
            }
            let Some(machine) = self.typed.machine_by_symbol(*symbol) else {
                continue;
            };
            if subjects.get(id) != Some(&true) {
                let scope = self.typed.symbols.get(*symbol).parent;
                if incomplete_scopes.contains_key(&scope)
                    || self
                        .typed
                        .machine_by_symbol(scope)
                        .is_none_or(|owner| owner.body_status != MachineBodyStatus::Complete)
                {
                    continue;
                }
            }
            let contracts = span(
                |span| self.typed.signature_contracts.span(span),
                machine.contracts,
                id,
                "contract span",
            )?;
            if !machine.is_public
                && self
                    .typed
                    .owned_conformance_realization(self.typed.lifetime_declaration_owner(*symbol))
                    .is_none()
                && machine.satisfies.is_empty()
                && !contracts.iter().any(|clause| {
                    clause.kind == SignatureContractKind::Requires
                        && clause.keyword_source_span.is_some()
                })
            {
                private.push(id);
            }
        }
        // Build/preparation code and declaration sidecars can refer to a
        // subject helper without becoming one of this module's callers.
        // Any such use keeps the input boundary open. A reached subset is
        // never mistaken for the helper's complete possible-use set.
        if private.is_empty() {
            return Ok(private);
        }
        let mut targets = Vec::with_capacity(private.len() * 2);
        for id in &private {
            let symbol = *terminal_check_tables::row(&self.symbols, *id, *id, Construct::Machine)?;
            targets.push(symbol);
            let (_, state) = self.declaration(*id, symbol)?;
            targets.push(state.symbol);
        }
        let invalid = || {
            refuse_at(
                diagnostic,
                Unserved::Machine("private input use with an invalid symbol"),
            )
        };
        if targets.iter().any(|symbol| !symbol.is_valid()) {
            return Err(invalid());
        }
        let lowered =
            crate::declare::references::LoweredSymbols::new(self.symbols.values().copied())
                .ok_or_else(invalid)?;
        // The closure and every witness of this program ask the same walk.
        let references = self.shared.declaration_references(self.typed);
        private.retain(|id| {
            let symbol = *self.symbols.get(*id).expect("candidate was read above");
            let state = self
                .declaration(*id, symbol)
                .expect("candidate declaration was checked")
                .1;
            [symbol, state.symbol]
                .iter()
                .all(|symbol| !references.referenced_outside(*symbol, &lowered))
        });
        Ok(private)
    }

    /// Prepare the bodies whose checked outcomes are available to this source
    /// unit. Public visibility does not move an exact local call across the
    /// unit boundary (state_contracts.md, "Local call summaries"). A
    /// dependency's public machines, abstract requirements and selected
    /// implementations still retain their separately checked interface
    /// contracts; a dependency's private helpers keep the summaries their own
    /// package's callers see when that package is checked as the subject. A
    /// private applied body can supply a result summary after its own returns
    /// have been checked.
    ///
    /// Scalar result inference currently adds ordinary contract clauses, so
    /// its roster remains private-only: stronger local facts must not silently
    /// become a public promise. That publication limitation does not restrict
    /// local outcome inference, which does not add a contract clause.
    pub(crate) fn local_summary_bodies(
        &self,
        entry: Option<MachineId>,
    ) -> Checked<LocalSummaryBodies> {
        let mut boundary = self.symbols.map(|_, _| (false, false));
        for id in entry.iter().chain(&self.requirements).chain(
            self.selections
                .iter()
                .map(|selection| &selection.implementation),
        ) {
            *boundary.get_mut(*id).ok_or_else(|| {
                refuse_at(
                    *id,
                    Unserved::Machine("local summary boundary without a machine"),
                )
            })? = (true, true);
        }
        for contract in &self.fixed_contracts {
            let id = *contract.machine();
            let current = boundary.get_mut(id).ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Machine("local contract boundary without a machine"),
                )
            })?;
            current.0 = true;
            current.1 |= matches!(contract, crate::read::FixedContract::Interface(_));
        }
        let mut local = LocalSummaryBodies {
            outcomes: Vec::with_capacity(self.subject_machines.len()),
            result_contracts: Vec::with_capacity(self.subject_machines.len()),
        };
        let mut complete_subject = self.symbols.map(|_, _| false);
        for &id in &self.subject_machines {
            *complete_subject.get_mut(id).ok_or_else(|| {
                refuse_at(id, Unserved::Machine("local subject without a machine"))
            })? = true;
        }
        for (id, &symbol) in self.symbols.iter() {
            let &(outcome_boundary, result_boundary) = boundary.get(id).ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Machine("local body without a contract boundary"),
                )
            })?;
            if outcome_boundary && result_boundary {
                continue;
            }
            let complete = complete_subject.get(id) == Some(&true);
            let local_subject = match &self.local_summary_scope {
                Some(scope) if !complete => crate::source_state::source_subjects::contains(
                    self.typed,
                    symbol,
                    scope.subjects(),
                    self.purpose,
                )
                .map_err(|reason| refuse_at(id, Unserved::Declaration(reason)))?,
                _ => complete,
            };
            let Some(machine) = self.typed.machine_by_symbol(symbol) else {
                continue;
            };
            // A dependency's private helper can be called only from its own
            // package, so each of those calls is an exact checked call inside
            // the dependency's verification unit. Importing the package must
            // not change that membership: the app that reaches `codes` sees
            // the same summary of its private `read` as `omega --check` on
            // the package root does. The helper's body is read and checked in
            // this compilation, so its summary is still proved, not trusted.
            let dependency_helper = !local_subject
                && !machine.is_public
                && machine.body_is_present
                && machine.body_status == MachineBodyStatus::Complete;
            if !local_subject && !dependency_helper {
                continue;
            }
            // Application copies are private symbols even when their source
            // declaration is public or belongs to an implementation.
            let template = crate::template_of(self.typed, symbol);
            let declaration = self.required_machine(
                id,
                template.unwrap_or(symbol),
                "local body's originating declaration",
            )?;
            if machine.satisfies.is_empty()
                && declaration.satisfies.is_empty()
                && self
                    .typed
                    .owned_conformance_realization(
                        self.typed.lifetime_declaration_owner(declaration.symbol),
                    )
                    .is_none()
            {
                // A conformance witness reads the implementation's private
                // helpers as subjects of its own unit: the implementation's
                // nested `machine ok() -> i32 { 0i32 }` is an exact checked
                // call there (`wiki/spec/language/state_contracts.md`, "Local
                // call summaries"). The implementation itself keeps its
                // requirement's contract, excluded above.
                let witness_subject = complete
                    || dependency_helper
                    || matches!(
                        self.local_summary_scope,
                        Some(crate::read::LocalSummaryScope::Witness(_))
                    );
                let outcome_subject = witness_subject;
                if !outcome_boundary && outcome_subject && template.is_none() {
                    local.outcomes.push(id);
                }
                let application = template.is_some()
                    || self.applied.binary_search_by_key(&id, |row| row.0).is_ok();
                if !result_boundary
                    && !machine.is_public
                    && !declaration.is_public
                    && (witness_subject
                        || (application
                            && machine.body_is_present
                            && machine.body_status == MachineBodyStatus::Complete))
                {
                    local.result_contracts.push(id);
                }
            }
        }
        Ok(local)
    }

    pub(in crate::read) fn next_identity(&self) -> Checked<MachineId> {
        MachineId::new(self.machine_rows.len() as u64 + 1).ok_or_else(|| {
            refuse_at(
                MachineId::new(1).expect("1 is nonzero"),
                Unserved::Machine("identity overflow"),
            )
        })
    }

    /// Reserve the machine before reading its signature. A clause can read
    /// another machine recursively, which must receive a later identity.
    /// The symbol and signature columns use the reserved row's identity.
    pub(in crate::read) fn reserve_row(&mut self, symbol: SymbolHandle) -> Checked<MachineId> {
        let id = self.next_identity()?;
        self.machine_rows.push(ReservedMachineRow::default());
        self.symbols.push(symbol);
        self.signatures.push(crate::body::Signature::unread());
        Ok(id)
    }

    /// Fills the row `reserve_row` reserved once the signature is read.
    pub(in crate::read) fn complete_row(&mut self, id: MachineId, row: MachineRow) -> Checked<()> {
        let lost = || {
            refuse_at(
                id,
                Unserved::Machine("a read signature lost its reserved row"),
            )
        };
        let reserved = self
            .machine_rows
            .get_mut(id)
            .filter(|row| !row.complete)
            .ok_or_else(lost)?;
        *self.signatures.get_mut(id).ok_or_else(lost)? = row.signature;
        *reserved = ReservedMachineRow {
            complete: true,
            context: row.context,
        };
        Ok(())
    }

    /// A refused signature leaves no row when its row is still the last.
    /// Otherwise machines its signature read hold later identities, so the
    /// row stays unread: lookups by symbol and `read_bodies` skip it, and the
    /// refusal already refuses the compilation.
    pub(in crate::read) fn abandon_row(&mut self, id: MachineId) {
        if self.machine_rows.len() as u64 != id.get() {
            return;
        }
        self.symbols.pop();
        self.signatures.pop();
        self.machine_rows.pop();
    }

    /// Reserves a row for `symbol`, reads it with `read` and fills it, or
    /// abandons it when `read` refuses.
    pub(in crate::read) fn read_row(
        &mut self,
        symbol: SymbolHandle,
        read: impl FnOnce(&mut Self, MachineId) -> Checked<MachineRow>,
    ) -> Checked<MachineId> {
        let id = self.reserve_row(symbol)?;
        match read(self, id) {
            Ok(row) => self.complete_row(id, row).map(|()| id),
            Err(refused) => {
                self.abandon_row(id);
                Err(refused)
            }
        }
    }

    /// A prepared selection that names a machine must have a declaration for its exact symbol.
    pub(in crate::read) fn required_machine(
        &self,
        id: MachineId,
        symbol: SymbolHandle,
        role: &str,
    ) -> Checked<&'t Machine> {
        self.typed.machine_by_symbol(symbol).ok_or_else(|| {
            crate::read::unavailable(
                id,
                format!("{role} {symbol:?} has no typed machine declaration"),
            )
        })
    }

    /// The typed-tree machine whose row `reserve_row` reserved at `id`.
    ///
    /// Only the row tables know which identities hold a row: a diagnostic
    /// identity taken from `next_identity`, or a row `abandon_row` removed,
    /// holds none. The reader refuses such an identity here rather than at
    /// each lookup.
    pub(crate) fn machine_symbol(&self, id: MachineId) -> Checked<SymbolHandle> {
        self.symbols.get(id).copied().ok_or_else(|| missing_row(id))
    }

    /// The signature in `id`'s reserved row: the placeholder until
    /// `complete_row` fills it (`row_is_read`), the read signature after.
    pub(crate) fn machine_signature(&self, id: MachineId) -> Checked<&crate::body::Signature> {
        self.signatures.get(id).ok_or_else(|| missing_row(id))
    }

    pub(crate) fn machine_context(&self, id: MachineId) -> Option<&MachineContext> {
        Some(&self.machine_rows.get(id)?.context)
    }

    /// The source names `complete_row` recorded in `id`'s reserved row.
    pub(crate) fn machine_names(&self, id: MachineId) -> Checked<&MachineNames> {
        self.machine_context(id)
            .map(|row| &row.names)
            .ok_or_else(|| missing_row(id))
    }

    pub(in crate::read) fn machine_names_mut(
        &mut self,
        id: MachineId,
    ) -> Option<&mut MachineNames> {
        Some(&mut self.machine_rows.get_mut(id)?.context.names)
    }

    /// Move the reader's names and value arguments into the published tables.
    pub(crate) fn publish_machine_rows(
        &mut self,
        elaboration: &mut terminal_check_tables::program::Elaboration,
    ) {
        elaboration.names = Default::default();
        elaboration.value_parameters = Default::default();
        elaboration.value_arguments = Default::default();
        for (id, row) in self.machine_rows.iter_mut() {
            // Content guarantees follow ordinary ones in the published contract.
            // Assemble their source text once from the final signature, then bind
            // every published guarantee obligation to its authored source span.
            if let Some(signature) = self.signatures.get(id) {
                row.context.names.ensures.extend(
                    signature
                        .content_ensures
                        .iter()
                        .map(|equation| equation.text.clone()),
                );
            }
            if let Some(machine) = elaboration.module.machine(id)
                && let Some(sources) = elaboration.sources.get_mut(id)
            {
                for (guarantee, text) in machine.ensures.iter().zip(&row.context.names.ensures) {
                    if let Some(span) = text.source
                        && let Some(origin) = sources.obligations.get_mut(guarantee.obligation)
                    {
                        *origin = terminal_check_tables::program::SourceOrigin::of(span);
                    }
                }
            }
            elaboration
                .names
                .push(std::mem::take(&mut row.context.names));
            elaboration
                .value_parameters
                .push(row.context.value_parameters);
            elaboration
                .value_arguments
                .push(std::mem::take(&mut row.context.value_arguments));
        }
    }

    /// Whether `id` names a machine whose signature has been read.
    pub(crate) fn row_is_read(&self, id: MachineId) -> bool {
        self.machine_rows.get(id).is_some_and(|row| row.complete)
    }

    /// Checking a declaration does not call its bare name. A boundary
    /// conformer is checked under its declared slot, without publishing a
    /// direct entry that a source call could use.
    pub(in crate::read) fn subject_machine(&mut self, symbol: SymbolHandle) -> Checked<MachineId> {
        let diagnostic = self.next_identity()?;
        let (declared, _) = self.declaration(diagnostic, symbol)?;
        if let Some((owner, requirement)) = self.conformer_requirement(diagnostic, declared)?
            && self
                .typed
                .trait_definition_by_symbol(owner)
                .is_some_and(|owner| owner.is_boundary)
        {
            return self.provider(symbol, owner, requirement.symbol);
        }
        self.machine(symbol)
    }

    /// The `MachineId` of a callee, reading its signature the first time.
    pub fn machine(&mut self, symbol: SymbolHandle) -> Checked<MachineId> {
        if let Some((_, refusal)) = self
            .refused_signatures
            .iter()
            .find(|(declaration, _)| *declaration == symbol)
        {
            return Err(refusal.clone());
        }
        if self.unapplied_map_body(symbol) && !(self.rigid && self.symbols.is_empty()) {
            return Err(refuse_at(
                self.next_identity()?,
                Unserved::Machine("generic map body needs its complete selected application"),
            ));
        }
        let diagnostic = self.next_identity()?;
        let (declared, entry) = self.declaration(diagnostic, symbol)?;
        // A body that calls a generic mathematical machine at concrete
        // machines names a closed copy of it. Such a copy would be a second
        // proof of a law the generic machine proves once, and its contract
        // is not read; only a clause or a generic machine's citation passes
        // machines to it (`read::templates`).
        if self.mathematical && self.generic_mathematical_origin(declared.symbol).is_some() {
            return Err(refuse_at(
                diagnostic,
                Unserved::Machine(
                    "body that calls a generic mathematical machine at concrete machines",
                ),
            ));
        }
        if self.returns_float_meaning(entry.return_type) {
            return Err(refuse_at(
                diagnostic,
                Unserved::Type("proof-only FloatMeaning has no runtime ABI"),
            ));
        }
        // The generic declaration is a proof subject. Source calls within its
        // body still need to go through the advertised boundary.
        let generic_subject =
            self.rigid && self.symbols.is_empty() && self.is_generic_template(declared);
        if !generic_subject
            && let Some((owner, requirement)) = self.conformer_requirement(diagnostic, declared)?
            && self
                .typed
                .trait_definition_by_symbol(owner)
                .is_some_and(|owner| owner.is_boundary)
        {
            return Err(self.boundary_conformer_call_refusal(
                diagnostic,
                declared,
                requirement.symbol,
                "named callee admission",
            ));
        }
        // An already discovered body keeps its existing machine identity.
        // A row whose signature is not read yet is not one.
        for position in 1..=self.symbols.len() as u64 {
            let id = MachineId::new(position).expect("positions start at 1");
            if self.implementation_body != Some(id)
                && self.symbols.get(id) == Some(&symbol)
                && self.row_is_read(id)
                && (!self.open_type_template(declared)
                    || self
                        .applied
                        .iter()
                        .any(|(read, _, caller)| *read == id && caller.is_none()))
            {
                return Ok(id);
            }
        }
        // Storage metadata may refer back to a previously checked predicate
        // helper. Its roster is closed to new machine declarations.
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::StorageDescription {
            return Err(refuse_at(
                diagnostic,
                Unserved::Declaration("machine admission after storage metadata"),
            ));
        }
        let id = diagnostic;
        let alternative = if self.symbols.is_empty() {
            self.alternative.clone()
        } else {
            None
        };
        let reading = match alternative {
            Some(alternative) => {
                let parameters = self.typed.machine_type_parameters(declared);
                if alternative.arguments.len() != parameters.len() {
                    return Err(refuse_at(
                        id,
                        Unserved::Machine("static alternative lost its complete binder roster"),
                    ));
                }
                Reading::Alternative(
                    alternative
                        .arguments
                        .into_iter()
                        .enumerate()
                        .filter(|(position, _)| {
                            parameters[*position].kind
                                == crate::source_state::data::TypeParameterKind::Type
                        })
                        .map(|(position, argument)| match argument {
                            crate::read::AlternativeArgument::Closed(argument) => {
                                self.value_type(id, argument).map(AlternativeValue::Value)
                            }
                            crate::read::AlternativeArgument::Rigid => {
                                Ok(AlternativeValue::Value(ValueType::Rigid(
                                    terminal_check_tables::values::RigidType(position as u32),
                                )))
                            }
                            crate::read::AlternativeArgument::CarrierFamily(family) => {
                                Ok(AlternativeValue::CarrierFamily(family))
                            }
                        })
                        .collect::<Checked<_>>()?,
                )
            }
            None if self.rigid && self.symbols.is_empty() => Reading::GenericEntry,
            // A mathematical machine generic over machines is read once,
            // with its parameters left open (`templates`). So is a theorem
            // over indexed data, whatever types the data is at (`families`).
            None if self.typed.machine_by_symbol(symbol).is_some_and(|machine| {
                self.mathematical_template(machine)
                    || self.open_type_template(machine)
                    || (self.mathematical && self.is_family_theorem(machine))
            }) =>
            {
                Reading::GenericEntry
            }
            _ => Reading::Closed,
        };
        self.read_machine(id, symbol, reading)
    }

    /// The member's body contract is an independent obligation of the
    /// refinement witness. Its identity is excluded from named-call lookup,
    /// so a recursive call cannot discover an unadvertised direct entry.
    pub fn implementation(
        &mut self,
        symbol: SymbolHandle,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
    ) -> Checked<MachineId> {
        self.requirement_body(
            symbol,
            declaring_trait,
            requirement,
            Reading::Implementation,
        )
    }

    /// Root the machine identified by an exact supply. An owning boundary
    /// conformer exposes its required entry. A row selecting a plain machine
    /// uses its own entry and owes a separate refinement witness.
    pub fn provider(
        &mut self,
        symbol: SymbolHandle,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
    ) -> Checked<MachineId> {
        self.requirement_body(symbol, declaring_trait, requirement, Reading::Provider)
    }

    fn requirement_body(
        &mut self,
        symbol: SymbolHandle,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
        reading: Reading,
    ) -> Checked<MachineId> {
        let id = self.next_identity()?;
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::StorageDescription {
            return Err(refuse_at(
                id,
                Unserved::Declaration("machine admission after storage metadata"),
            ));
        }
        let (machine, _) = self.declaration(id, symbol)?;
        let bound = self
            .conformer_requirement(id, machine)?
            .map(|(owner, required)| (owner, required.symbol));
        if let Some((owner, required)) = bound
            && (owner != declaring_trait || !self.applies_requirement(required, requirement))
        {
            return Err(refuse_at(
                id,
                Unserved::Machine("conformance witness cannot rebind a declared requirement"),
            ));
        }
        if bound.is_some() {
            if matches!(reading, Reading::Provider)
                && let Some((known, _)) = self.symbols.iter().find(|(known, source)| {
                    Some(*known) != self.implementation_body
                        && **source == symbol
                        && self.row_is_read(*known)
                })
            {
                return Ok(known);
            }
            let own_witness = matches!(reading, Reading::Implementation);
            let id = self.read_machine(id, symbol, reading)?;
            if own_witness {
                self.implementation_body = Some(id);
            }
            Ok(id)
        } else if self.rigid && matches!(reading, Reading::Implementation) {
            let id = self.read_machine(id, symbol, reading)?;
            self.implementation_body = Some(id);
            Ok(id)
        } else {
            self.machine(symbol)
        }
    }

    /// Reads the signature of `symbol` as a new machine and records it,
    /// returning its identity; `diagnostic` locates a refusal made before
    /// the identity is reserved. The scope of whichever machine was being
    /// read is put back afterwards: a callee is discovered in the middle of
    /// its caller's body.
    fn read_machine(
        &mut self,
        diagnostic: MachineId,
        symbol: SymbolHandle,
        reading: Reading,
    ) -> Checked<MachineId> {
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::StorageDescription {
            return Err(refuse_at(
                diagnostic,
                Unserved::Declaration("machine admission after storage metadata"),
            ));
        }
        if self.unapplied_map_body(symbol)
            && !matches!(reading, Reading::GenericEntry)
            && !(self.rigid && matches!(&reading, Reading::Applied(_)))
            && !(self.rigid && matches!(reading, Reading::Implementation))
        {
            return Err(refuse_at(
                diagnostic,
                Unserved::Machine("generic map body needs its complete selected application"),
            ));
        }
        let id = self.read_row(symbol, |program, id| {
            program.machine_row(id, symbol, &reading)
        })?;
        if matches!(reading, Reading::GenericEntry | Reading::Alternative(_)) {
            let (machine, _) = self.declaration(id, symbol)?;
            let parameters = self.typed.machine_type_parameters(machine);
            if !parameters.is_empty()
                && parameters.iter().all(|parameter| {
                    matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Type
                            | crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                    )
                })
            {
                // The signature scope holds every type slot in declaration order,
                // including the map arguments inherited by a private helper.
                let arguments =
                    terminal_check_tables::row(&self.machine_rows, id, id, Construct::Machine)?
                        .context
                        .scope
                        .iter()
                        .map(|(_, value)| *value)
                        .collect();
                self.register_application(id, arguments, None);
            }
        }
        self.closed_callback_requirements(id, symbol)?;
        Ok(id)
    }

    /// Reading a contract can discover another application before the caller
    /// finishes. Lookups by machine ID require the order of allocation.
    fn register_application(
        &mut self,
        machine: MachineId,
        arguments: Vec<ValueType>,
        caller: Option<MachineId>,
    ) {
        let position = self
            .applied
            .partition_point(|(known, _, _)| *known < machine);
        self.applied.insert(position, (machine, arguments, caller));
    }

    /// The rows of machine `id`, `symbol` read as `reading`.
    fn machine_row(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
        reading: &Reading,
    ) -> Checked<MachineRow> {
        let outer = std::mem::take(&mut self.scope);
        let outer_source = self.source_scope.clone();
        if matches!(
            reading,
            Reading::Closed | Reading::Implementation | Reading::Provider
        ) {
            self.source_scope = Default::default();
        }
        if let Reading::Alternative(_) = reading
            && let Some(alternative) = &self.alternative
        {
            let (machine, _) = self.declaration(id, symbol)?;
            let bindings = self
                .typed
                .machine_type_parameters(machine)
                .iter()
                .zip(&alternative.arguments)
                .filter_map(|(parameter, argument)| match argument {
                    crate::read::AlternativeArgument::Closed(reference) => {
                        Some((parameter.symbol, *reference))
                    }
                    _ => None,
                })
                .collect();
            self.source_scope = self.extended_source_scope(bindings);
        }
        let outer_widths = std::mem::take(&mut self.const_scope);
        let outer_rigid_carriers = std::mem::take(&mut self.rigid_carriers);
        // An elided lifetime in the signature is a fresh parameter of this
        // machine, which each call instantiates (`regions::Elision`).
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(symbol),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, symbol);
        let read = self.signature(id, symbol, reading);
        self.lifetime_owner = owner;
        self.elision = elision;
        let scope = std::mem::replace(&mut self.scope, outer);
        let source_scope = std::mem::replace(&mut self.source_scope, outer_source);
        let widths = std::mem::replace(&mut self.const_scope, outer_widths);
        let rigid_carriers = std::mem::replace(&mut self.rigid_carriers, outer_rigid_carriers);
        let (signature, names, value_parameters, synthetic_width_binders) =
            read.map_err(|refusal| {
                let refusal = self.read_failure_at(refusal, symbol, "the signature");
                if self.collected.is_some()
                    && !self
                        .refused_signatures
                        .iter()
                        .any(|(declaration, _)| *declaration == symbol)
                {
                    self.refused_signatures.push((symbol, refusal.clone()));
                }
                refusal
            })?;
        self.admitted_declarations.include(symbol);
        if matches!(
            reading,
            Reading::GenericEntry | Reading::Alternative(_) | Reading::Applied(_)
        ) || (self.rigid && matches!(reading, Reading::Implementation))
        {
            let (machine, _) = self.declaration(id, symbol)?;
            // The signature already retained each logical parameter's contract
            // and header position. Only unresolved source binders belong here.
            let callable_parameters = self.typed.machine_callable_parameters(machine);
            let binders = self
                .generic_parameters(id, machine)?
                .into_iter()
                .chain(callable_parameters.iter())
                .filter(|parameter| {
                    !matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Proof { .. }
                    )
                })
                .map(|parameter| parameter.symbol);
            let mut known = self
                .generic_binders
                .iter()
                .copied()
                .map(|binder| (binder, ()))
                .collect::<arena::HandleKeyMap<SymbolHandle, _>>();
            for binder in binders {
                if known.insert(binder, ()).is_none() {
                    self.generic_binders.push(binder);
                }
            }
        }
        Ok(MachineRow {
            signature,
            context: MachineContext {
                names,
                value_parameters,
                value_arguments: Vec::new(),
                scope,
                source_scope,
                const_scope: widths,
                rigid_carriers,
                synthetic_width_binders,
            },
        })
    }

    /// Read the generic callee at the actual type tuple. Its body supplies
    /// inferred effects through the ordinary closure reader, while its
    /// template remains an independent checking obligation.
    pub(in crate::read) fn application(
        &mut self,
        caller: MachineId,
        symbol: SymbolHandle,
        supplied: ApplicationTypes<'_>,
    ) -> Checked<MachineId> {
        let (mut arguments, mut bindings, map_arguments) = match supplied {
            ApplicationTypes::Machine(types, bindings) => (types, bindings, None),
            ApplicationTypes::SelectedMap(arguments) => (Vec::new(), Vec::new(), arguments),
        };
        if let Some(map) = self.typed.enclosing_source_conformance(symbol) {
            let parameters = self.typed.conformance_type_parameters(map);
            let mut enclosing = Vec::with_capacity(parameters.len() + arguments.len());
            if let Some(written) = map_arguments {
                if !self.rigid || parameters.len() != written.len() {
                    return Err(refuse_at(
                        caller,
                        Unserved::Call("symbolic map argument roster differs from its constructor"),
                    ));
                }
                for (parameter, &reference) in parameters.iter().zip(written) {
                    enclosing.push(self.value_type(caller, reference)?);
                    bindings.push((parameter.symbol, reference));
                }
            } else {
                let scope = self
                    .machine_context(caller)
                    .map(|row| &row.scope)
                    .ok_or_else(|| {
                        refuse_at(caller, Unserved::Call("map member lost its calling scope"))
                    })?;
                for parameter in parameters {
                    let (_, value) = scope
                        .iter()
                        .find(|(binder, _)| *binder == parameter.symbol)
                        .ok_or_else(|| {
                            refuse_at(
                                caller,
                                Unserved::Call(
                                    "map member has no supplied type for its enclosing binder",
                                ),
                            )
                        })?;
                    enclosing.push(*value);
                }
            }
            enclosing.append(&mut arguments);
            arguments = enclosing;
        } else if map_arguments.is_some() {
            return Err(refuse_at(
                caller,
                Unserved::Call("named member lost its supplying map"),
            ));
        }
        if let Some((id, _, _)) = self.applied.iter().find(|(id, applied, _)| {
            self.symbols.get(*id) == Some(&symbol) && self.same_type_arguments(applied, &arguments)
        }) {
            return Ok(*id);
        }
        // Exact recurrence reuses the tuple above. A new tuple cannot revisit
        // its introducing template: expanding changing-type recursion has no
        // established finite body closure. Every stored parent is an earlier
        // machine, so this walk cannot itself follow a cycle.
        let has_caller = self.symbols.get(caller).is_some();
        let mut ancestor = has_caller.then_some(caller);
        while let Some(current) = ancestor {
            if self.machine_symbol(current)? == symbol
                && !self
                    .machine_context(current)
                    .map(|row| &row.scope)
                    .is_some_and(|scope| {
                        let enclosing: Vec<_> = scope.iter().map(|(_, value)| *value).collect();
                        self.same_type_arguments(&enclosing, &arguments)
                    })
            {
                return Err(refuse_at(
                    caller,
                    Unserved::Call("recursive generic type application changes its arguments"),
                ));
            }
            let Ok(position) = self.applied.binary_search_by_key(&current, |row| row.0) else {
                break;
            };
            ancestor = self.applied[position].2;
            if ancestor.is_some_and(|parent| parent >= current) {
                return Err(refuse_at(
                    caller,
                    Unserved::Call("type application has an invalid caller ancestry"),
                ));
            }
        }
        let diagnostic = self.next_identity()?;
        let scope = self.extended_source_scope(bindings);
        let outer = std::mem::replace(&mut self.source_scope, scope);
        let read = self.read_machine(diagnostic, symbol, Reading::Applied(arguments.clone()));
        self.source_scope = outer;
        let id = read?;
        self.register_application(id, arguments, has_caller.then_some(caller));
        // The body is read under its own public input contract. Reading it
        // for effect inference does not let caller facts narrow that boundary.
        self.fixed_contracts
            .push(if self.unapplied_map_body(symbol) {
                crate::read::FixedContract::Interface(id)
            } else {
                crate::read::FixedContract::Inputs(id)
            });
        let inherited = self.typed.machine_by_symbol(symbol).is_some_and(|machine| {
            self.typed
                .machine_type_parameters(machine)
                .iter()
                .all(|parameter| {
                    self.typed.symbols.get(parameter.symbol).parent != symbol
                        && self.generic_binders.contains(&parameter.symbol)
                })
        });
        if !inherited {
            self.applications.push(id);
        }
        Ok(id)
    }

    /// Whether `applied` is `requirement` itself or one closed application
    /// of it: a generic member's instance (`keep<u8>`) is bound to the
    /// requirement `keep<T>` it was prepared from.
    pub(in crate::read) fn applies_requirement(
        &self,
        applied: SymbolHandle,
        requirement: SymbolHandle,
    ) -> bool {
        applied == requirement
            || self
                .typed
                .closed_requirement_application(applied)
                .is_some_and(|closed| closed.template == requirement)
    }

    /// The requirement `requirement` as `declaring_trait` declares it.
    pub(in crate::read) fn declared_requirement(
        &self,
        id: MachineId,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
    ) -> Checked<&'t StateSignature> {
        let typed = self.typed;
        if let Some(closed) = typed.closed_requirement_application(requirement) {
            if closed.declaring_trait != declaring_trait
                || !typed
                    .trait_machine_signature(closed.template)
                    .is_some_and(|(owner, _)| owner.symbol == declaring_trait)
            {
                return Err(crate::read::unavailable(
                    id,
                    "the applied requirement belongs to another trait",
                ));
            }
            typed
                .require_closed_requirement_call_application(requirement, closed.application)
                .map_err(|reason| crate::read::unavailable(id, reason))?;
            return Ok(closed.signature);
        }
        typed
            .trait_definition_by_symbol(declaring_trait)
            .and_then(|declaration| {
                typed
                    .trait_machine_signatures(declaration)
                    .iter()
                    .find(|signature| signature.symbol == requirement)
            })
            .ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Machine("requirement that its trait does not declare"),
                )
            })
    }

    /// Both sides of a generic witness read applications in the same source
    /// binder scope as the machine whose contract they compare.
    fn retain_rigid_scope(&mut self) {
        let mut source = (*self.source_scope).clone();
        source
            .rigid_parameters
            .extend(self.scope.iter().filter_map(|(binder, value)| {
                self.logical_parameter(*value).is_some().then_some(*binder)
            }));
        self.source_scope = std::sync::Arc::new(source);
    }

    /// An inherited clause was written against the trait's parameters and operations.
    /// Read it using the type arguments and members of this implementation's map.
    fn with_member_conformance<T>(
        &mut self,
        member: SymbolHandle,
        read: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<T> {
        let conformance = self
            .typed
            .owned_conformance_realization(member)
            .map(|(conformance, _)| conformance.symbol);
        let outer = std::mem::replace(&mut self.witness_conformance, conformance);
        let result = read(self);
        self.witness_conformance = outer;
        result
    }

    /// The first machine of a conformance witness: the requirement's
    /// signature and contract at `arguments`, the literals of its value
    /// parameters, on a body the caller supplies. The second value says
    /// whether that contract came from `expected` or from the
    /// implementation's own declarations.
    pub fn witnessed(
        &mut self,
        declaring_trait: SymbolHandle,
        requirement: SymbolHandle,
        arguments: &[semantic_vocabulary::ScalarTerm],
        implementation: SymbolHandle,
        expected: Option<&'t StateSignature>,
    ) -> Checked<(MachineId, WitnessRequirement)> {
        let mut source = WitnessRequirement::Declared;
        let id = self.next_identity()?;
        if self.rigid {
            let machine =
                self.required_machine(id, implementation, "generic witness implementation")?;
            self.scope = self.generic_scope(id, machine)?;
            self.retain_rigid_scope();
        }
        let mut declared = self.declared_requirement(id, declaring_trait, requirement)?;
        // An owning body's unique map is also the witness's application.
        // Recover that same prepared contract rather than checking a bare
        // generic declaration or borrowing another implementation's scope.
        if let Some(machine) = self.typed.machine_by_symbol(implementation)
            && let Some((owner, applied)) = self.conformer_requirement(id, machine)?
        {
            if owner != declaring_trait || !self.applies_requirement(applied.symbol, requirement) {
                return Err(refuse_at(
                    id,
                    Unserved::Machine("conformance witness cannot rebind a declared requirement"),
                ));
            }
            declared = applied;
        } else if self
            .typed
            .trait_definition_by_symbol(declaring_trait)
            .is_some_and(|owner| {
                !owner.type_parameters.is_empty() || !owner.lifetime_parameters.is_empty()
            })
            || (!self.rigid && !declared.type_parameters.is_empty())
        {
            // A body a reference row selects (`Render::paint = red;`) owns
            // no map, so the requirement it refines is the one the selecting
            // conformance applies: `Red satisfies Render<u8>` applies
            // `Render<u8>`. The selected call retains exactly that header.
            // Without a call there is no application to read it at.
            declared = expected
                .filter(|applied| {
                    self.typed
                        .closed_requirement_application(applied.symbol)
                        .map_or(applied.symbol, |closed| closed.template)
                        == requirement
                })
                .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Machine("witness needs its exact closed trait application"),
                    )
                })?;
            source = WitnessRequirement::Selected;
        }
        if expected.is_some_and(|signature| {
            signature.symbol != requirement
                && self
                    .typed
                    .closed_requirement_application(signature.symbol)
                    .map_or(signature.symbol, |application| application.template)
                    != requirement
        }) {
            return Err(refuse_at(
                id,
                Unserved::Machine("selected witness names another public declaration"),
            ));
        }
        // The requirement applied by the implementation's map names that
        // implementation's binders; its view is read for the implementation.
        let owner = self
            .unapplied_map_body(implementation)
            .then_some(implementation)
            .or(self.signature_view_owner);
        let outer = std::mem::replace(&mut self.signature_view_owner, owner);
        let witnessed = self.with_member_conformance(implementation, |program| {
            if program.rigid {
                let implementation =
                    program.required_machine(id, implementation, "refinement implementation")?;
                program.with_method_parameters(id, implementation, declared, |program| {
                    program.witnessed_signature(declared, arguments, expected)
                })
            } else {
                program.witnessed_signature(declared, arguments, expected)
            }
        });
        self.signature_view_owner = outer;
        Ok((witnessed?, source))
    }

    pub(crate) fn witnessed_signature(
        &mut self,
        declared: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
        expected: Option<&'t StateSignature>,
    ) -> Checked<MachineId> {
        self.read_row(declared.symbol, |program, id| {
            program.witnessed_row(id, declared, arguments, expected)
        })
    }

    fn witnessed_row(
        &mut self,
        id: MachineId,
        declared: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
        expected: Option<&'t StateSignature>,
    ) -> Checked<MachineRow> {
        let ((signature, names), value_parameters) = if self.rigid && arguments.is_empty() {
            // The witness receives each unspecialized const as a typed input,
            // just like the declaration whose contract it checks.
            let parameters = self.requirement_value_sources(id, declared)?.len();
            let header =
                self.applied_requirement_signature(id, declared, RequirementValues::Rigid)?;
            (header, parameters)
        } else {
            (self.requirement_signature(id, declared, arguments)?, 0)
        };
        self.retain_requirement_policy(id, declared, declared.symbol)?;
        self.admitted_declarations.include(declared.symbol);
        // The owning-row query chooses the witness contract. A selected call
        // must agree with it; the call cannot replace the body's requirement
        // or supply a different public contract to make the witness pass.
        if let Some(expected_source) = expected.filter(|expected| *expected != declared) {
            let (mut expected, _) = self.requirement_signature(
                id,
                expected_source,
                if expected_source.type_parameters.is_empty() {
                    &[]
                } else {
                    arguments
                },
            )?;
            // The two headers can introduce distinct names for the same
            // lifetime parameters. Substitution must preserve both signatures
            // in either direction before we compare the rest of the contract.
            if expected != signature
                && self.same_signature(id, &signature, &expected, expected_source.symbol)?
                && self.same_signature(id, &expected, &signature, declared.symbol)?
            {
                expected.parameters.clone_from(&signature.parameters);
                expected.result = signature.result;
                for (selected, witnessed) in expected.borrowed.iter_mut().zip(&signature.borrowed) {
                    selected.regions = witnessed.regions;
                }
            }
            if expected != signature {
                return Err(refuse_at(
                    id,
                    Unserved::Machine(
                        "selected call disagrees with its independent public witness",
                    ),
                ));
            }
        }
        Ok(MachineRow {
            signature,
            context: MachineContext {
                names,
                value_parameters,
                value_arguments: arguments.to_vec(),
                scope: self.scope.clone(),
                source_scope: self.source_scope.clone(),
                const_scope: Vec::new(),
                ..Default::default()
            },
        })
    }

    /// Read the supplied public contract as a distinct logical requirement.
    /// The witness never reads or executes the supplied body.
    #[cfg(any(test, feature = "test-support"))]
    pub fn callable_contract(
        &mut self,
        supplied: crate::CallableDeclaration<'t>,
    ) -> Checked<MachineId> {
        let id = match supplied {
            crate::CallableDeclaration::Signature(signature) => {
                self.witnessed_signature(signature, &[], None)?
            }
            crate::CallableDeclaration::Machine(symbol) => {
                self.read_machine(self.next_identity()?, symbol, Reading::Closed)?
            }
        };
        self.requirements.push(id);
        Ok(id)
    }

    /// Read the headers of authored requirements in this check form.
    pub(in crate::read) fn declared_requirement_headers(
        &self,
    ) -> impl Iterator<Item = (SymbolHandle, MachineId)> + '_ {
        self.requirement_headers
            .iter()
            .filter_map(|(origin, machine)| match origin {
                RequirementHeaderOrigin::Declared(declaration) => Some((*declaration, *machine)),
                RequirementHeaderOrigin::CallableParameter(_)
                | RequirementHeaderOrigin::AppliedService { .. } => None,
            })
    }

    /// Read a template requirement as a bodyless machine with rigid inputs
    /// so the checker judges its contract for every admitted application.
    pub(crate) fn generic_requirement(&mut self, declared: &StateSignature) -> Checked<MachineId> {
        let parameters = self.typed.state_signature_type_parameters(declared);
        self.scope = crate::read::type_parameters::rigid_type_scope(parameters);
        std::sync::Arc::make_mut(&mut self.source_scope)
            .rigid_parameters
            .extend(parameters.iter().map(|parameter| parameter.symbol));
        self.rigid_requirement_header(declared)
    }

    /// Static callables are checked in the receiving type scope in both an
    /// open declaration and a generic caller's application of that declaration.
    fn rigid_requirement_header(&mut self, declared: &StateSignature) -> Checked<MachineId> {
        let context = self.next_identity()?;
        for parameter in self.typed.state_signature_type_parameters(declared) {
            if let crate::source_state::data::TypeParameterKind::Machine { contract } =
                &parameter.kind
            {
                let signature = self
                    .typed
                    .machine_parameter_contract_view(contract)
                    .ok_or_else(|| {
                        refuse_at(
                            context,
                            Unserved::Call(
                                "a requirement callback needs its declared callable contract",
                            ),
                        )
                    })?
                    .signature();
                let has_own_type_parameters = self
                    .typed
                    .state_signature_type_parameters(signature)
                    .iter()
                    .any(|inner| {
                        inner.kind == crate::source_state::data::TypeParameterKind::Type
                            && !self.scope.iter().any(|(binder, _)| *binder == inner.symbol)
                    });
                if !has_own_type_parameters {
                    self.binder_requirement(parameter.symbol, signature, &[])?;
                }
            }
        }
        self.requirement_form(
            RequirementHeaderOrigin::Declared(declared.symbol),
            declared,
            RequirementValues::Rigid,
        )
    }

    /// A call uses the types supplied by its caller. Reading the requirement's
    /// own template separately still checks its contract for every type.
    pub(in crate::read) fn applied_requirement(
        &mut self,
        caller: MachineId,
        declared: &StateSignature,
        types: Vec<ValueType>,
        type_sources: Vec<(SymbolHandle, TypeReferenceHandle)>,
    ) -> Checked<MachineId> {
        let parameters = self.typed.state_signature_type_parameters(declared);
        let binders: Vec<_> = parameters
            .iter()
            .filter(|parameter| {
                parameter.kind == crate::source_state::data::TypeParameterKind::Type
            })
            .map(|parameter| parameter.symbol)
            .collect();
        if binders.len() != types.len() {
            return Err(refuse_at(
                caller,
                Unserved::Call("requirement application lost its type argument tuple"),
            ));
        }
        let source = self.extended_source_scope(type_sources);
        let outer_source = std::mem::replace(&mut self.source_scope, source);
        let outer = std::mem::replace(&mut self.scope, binders.into_iter().zip(types).collect());
        let header = self.rigid_requirement_header(declared);
        self.scope = outer;
        self.source_scope = outer_source;
        header
    }

    /// A generic body calls the applied public contract, with its own binders
    /// still rigid. Different receiving contracts must have distinct headers.
    pub(in crate::read) fn applied_service_requirement(
        &mut self,
        caller: MachineId,
        target: SymbolHandle,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'t>,
    ) -> Checked<MachineId> {
        let refused = |what| refuse_at(caller, Unserved::Call(what));
        let (owner, declared) = self
            .typed
            .trait_machine_signature(target)
            .filter(|(owner, signature)| {
                owner.is_boundary
                    && signature.symbol == target
                    && signature.type_parameters.is_empty()
                    && signature.lifetime_parameters.is_empty()
            })
            .ok_or_else(|| refused("open service call needs its exact declared method"))?;
        if crate::source_state::boundary_completions::boundary_requirement_completion(
            self.typed, target,
        ) != semantic_vocabulary::BoundaryCompletion::NormalReturn
        {
            return Err(refused(
                "open service call requires its declared completion",
            ));
        }
        let receiving = scope
            .declaring_scope(self.typed, owner.symbol)
            .ok_or_else(|| refused("open service call names another declaring receiver"))?;
        let receiver = receiving
            .callable_contract_key(self.typed)
            .ok_or_else(|| refused("open service call lost its complete receiving contract"))?;
        let header = self
            .typed
            .applied_callable_signature(&receiving, target)
            .or_else(|| {
                receiving
                    .keeps_declared_signatures(self.typed)
                    .then_some(declared)
            })
            .ok_or_else(|| refused("open service call lost its applied requirement header"))?;
        self.requirement_form(
            RequirementHeaderOrigin::AppliedService {
                requirement: target,
                receiver,
            },
            header,
            RequirementValues::Rigid,
        )
    }

    /// Read the requirement for the exact literals supplied by a call.
    pub(in crate::read) fn requirement(
        &mut self,
        declared: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<MachineId> {
        self.requirement_form(
            RequirementHeaderOrigin::Declared(declared.symbol),
            declared,
            RequirementValues::Bound(arguments),
        )
    }

    /// Two callback parameters may promise the same requirement. Keep each
    /// parameter as the identity of its call in the generic body.
    pub(in crate::read) fn binder_requirement(
        &mut self,
        parameter: SymbolHandle,
        declared: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<MachineId> {
        // The selected trait member supplies its signature. Type arguments in
        // that signature can refer to binders in the declaration that uses it.
        let owner = self.typed.symbols.get(parameter).parent;
        let previous = self.signature_view_owner.replace(owner);
        let applied = self.requirement_form(
            RequirementHeaderOrigin::CallableParameter(parameter),
            declared,
            RequirementValues::Bound(arguments),
        );
        self.signature_view_owner = previous;
        applied
    }

    fn requirement_form(
        &mut self,
        origin: RequirementHeaderOrigin,
        declared: &StateSignature,
        values: RequirementValues<'_>,
    ) -> Checked<MachineId> {
        let symbol = match origin {
            RequirementHeaderOrigin::Declared(symbol)
            | RequirementHeaderOrigin::AppliedService {
                requirement: symbol,
                ..
            }
            | RequirementHeaderOrigin::CallableParameter(symbol) => symbol,
        };
        let (arguments, parameters) = match values {
            RequirementValues::Bound(arguments) => (arguments, 0),
            RequirementValues::Rigid => (
                &[][..],
                self.requirement_value_sources(self.next_identity()?, declared)?
                    .len(),
            ),
        };
        for &(known, id) in &self.requirement_headers {
            if known == origin
                && self.symbols.get(id) == Some(&symbol)
                && let Some(row) = self.machine_context(id)
                && row.value_arguments == arguments
                && row.value_parameters == parameters
                && row.scope == self.scope
                && row.source_scope == self.source_scope
            {
                return Ok(id);
            }
        }
        let id = self.read_row(symbol, |program, id| {
            let (signature, names) = program.applied_requirement_signature(id, declared, values)?;
            program.retain_requirement_policy(id, declared, declared.symbol)?;
            if let RequirementHeaderOrigin::CallableParameter(parameter) = origin
                && let Some((declaration, statement)) =
                    callback_result_relation_statement(id, parameter, &signature)?
                && !program
                    .callback_result_relations
                    .iter()
                    .any(|(known, _, _)| *known == id)
            {
                program
                    .callback_result_relations
                    .push((id, declaration, statement));
            }
            if matches!(values, RequirementValues::Rigid) {
                program.generic_binders.extend(
                    program
                        .typed
                        .state_signature_type_parameters(declared)
                        .iter()
                        .map(|parameter| parameter.symbol),
                );
            }
            // The binder identifies this abstract call target. Its published
            // checks and declaration selections belong to the requirement.
            program.admitted_declarations.include(declared.symbol);
            Ok(MachineRow {
                signature,
                context: MachineContext {
                    names,
                    value_parameters: parameters,
                    value_arguments: arguments.to_vec(),
                    scope: program.scope.clone(),
                    source_scope: program.source_scope.clone(),
                    const_scope: Vec::new(),
                    ..Default::default()
                },
            })
        })?;
        self.requirements.push(id);
        self.requirement_headers.push((origin, id));
        Ok(id)
    }

    pub(in crate::read) fn callback_result_relation_declaration(
        parameter: SymbolHandle,
    ) -> semantic_vocabulary::ClauseDeclaration {
        semantic_vocabulary::ClauseDeclaration::Source {
            supplier: None,
            member: (parameter.arena_index(), parameter.generation()),
        }
    }

    /// State clauses outside their formals' existing membership remain
    /// unserved. The shared contract reader applies the same membership rule
    /// when reading a machine or requirement's ordinary `requires` clauses.
    fn contracts_restate_formal_domains(&self, state: &crate::source_state::state::State) -> bool {
        let typed = self.typed;
        typed.state_contracts(state).iter().all(|contract| {
            contract.kind == crate::source_state::signature::SignatureContractKind::Requires
                && contract.binding.is_none()
                && typed
                    .proof_facts
                    .span_or_empty(contract.facts)
                    .iter()
                    .all(|fact| {
                        self.typed
                            .fact_restates_formal_domain(typed.state_parameters(state), fact)
                    })
        })
    }

    /// Where `declaration` is written, for a rule it breaks as a whole.
    pub(in crate::read) fn declared_at(&self, declaration: SymbolHandle) -> crate::SourceOrigin {
        self.typed.symbols.symbol_source_span(declaration).map_or(
            crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            crate::SourceOrigin::of,
        )
    }

    /// Refuses a demanded declaration that holds a request no pass served,
    /// or rejects one that holds a violation (`crate::source_state::deferred_refusals`).
    /// Typing and typed preparation see the whole program with every library
    /// and record such a row on its declaration instead of refusing programs
    /// that never reach it; this is where it is raised. Every machine read
    /// passes here, as an entry, a Build selection, a subject declaration or
    /// a callee, so a declaration with a row is never read through.
    pub(in crate::read) fn served(&self, id: MachineId, declaration: SymbolHandle) -> Checked<()> {
        // The structural type itself carries a pending layout application.
        // A use that consumes geometry must settle it for its exact target.
        let row = self
            .typed
            .deferred_refusals_of(declaration)
            .filter(|row| {
                row.request
                    != crate::source_state::deferred_refusals::DeferredRequest::LayoutPolicyStorage
            })
            .min_by_key(|row| !row.request.is_violation());
        let Some(row) = row else {
            return Ok(());
        };
        // Violations remain errors even when their statement is unreachable;
        // an unsupported preparation request remains an unavailable judgment.
        let source = SourceOrigin::of(row.source_span);
        let mut refusal = if row.request.is_violation() {
            crate::reject(id, source, row.request.construct())
        } else {
            refuse_at(id, Unserved::Declaration(row.request.construct()))
                .with_source_span(source.span())
        };
        if !row.detail.is_empty() {
            refusal.detail.push_str(": ");
            refusal.detail.push_str(&row.detail);
        }
        Err(refusal)
    }

    pub(in crate::read) fn declaration(
        &self,
        id: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<(&'t Machine, &'t State)> {
        let typed = self.typed;
        if !symbol.is_valid() {
            return Err(refuse_at(id, Unserved::Spelling("callee without a symbol")));
        }
        let machine = typed
            .machine_by_symbol(symbol)
            .ok_or_else(|| refuse_at(id, Unserved::Call("target is not a machine declaration")))?;
        // A data declaration is not a code namespace, even when all
        // arguments are explicit (machines.md, "Static declarations and
        // explicit state"). Test retained attachment, not name spelling:
        // module, trait and lexical qualification remain independent.
        // Sealed core compiler boundary namespaces (e.g. X86StaticInterruptScope::run)
        // are compiler-owned declarations, not user data-owned machines.
        let sealed_boundary_namespace = machine.has_bodyless_signature()
            && machine.supply_mode == source_declarations::MachineSupplyMode::Boundary
            && self.typed.sealed_callable(machine.symbol).is_some();
        if machine.has_data_owner() && !sealed_boundary_namespace {
            return Err(crate::reject(
                id,
                SourceOrigin::of(
                    self.typed
                        .symbols
                        .symbol_provenance_source_span(machine.symbol)
                        .unwrap_or_default(),
                ),
                "a data declaration cannot own a machine; declare an ordinary static machine",
            ));
        }
        let states = span(
            |span| typed.machine_states.span(span),
            machine.states,
            id,
            "state span",
        )?;
        let Some([state]) = states.as_array() else {
            return Err(refuse_at(id, Unserved::Machine("not exactly one state")));
        };
        Ok((machine, state))
    }

    fn machine_shape(&self, id: MachineId, machine: &Machine, reading: &Reading) -> Checked<()> {
        let reading = if self.rigid && matches!(reading, Reading::Implementation) {
            &Reading::GenericEntry
        } else {
            reading
        };
        let unserved = |what| Err(refuse_at(id, Unserved::Machine(what)));
        if self
            .typed
            .executable_application_template(machine.symbol)
            .map_err(|what| refuse_at(id, Unserved::Machine(what)))?
            .is_some()
        {
            for state in self.typed.machine_states(machine) {
                self.typed
                    .executable_callable_template(state.symbol)
                    .map_err(|what| refuse_at(id, Unserved::Machine(what)))?
                    .ok_or_else(|| {
                        refuse_at(
                            id,
                            Unserved::Machine("generated entry has no retained application"),
                        )
                    })?;
            }
        }
        // The entry of a generic check form keeps its parameters, each
        // rigid; a generic machine it calls is read at the call's type
        // arguments; every other machine is closed.
        let generic_entry = matches!(reading, Reading::GenericEntry);
        if machine.lexical_region_origin.is_some() {
            return unserved("lexical region origin");
        }
        // A token spelling associates this ordinary declaration with a source
        // operator occurrence. Typing prepares its unique closed selection as
        // a call, retaining the authored choice and ordered operands. The
        // spelling contributes no receiver or checking evidence: read this
        // complete machine's signature, contracts and body by the same path.
        // An unselected target family is also a boundary. Report the missing
        // target decision before the generic boundary-body refusal.
        if machine.target.is_some()
            || machine.authored_target.is_some()
            || machine.target_family_interface
        {
            let mut refusal = refuse_at(id, Unserved::Machine("target selection"));
            refusal.detail.push_str(&format!(
                "; declaration `{}` ({:?}); target={:?}; authored target={:?}; family interface={}; purpose={:?}; supply={:?}; body={:?}; declared at {:?}",
                self.typed.symbols.display_path(machine.symbol, "::"),
                machine.symbol,
                machine.target.as_ref().map(|target| target.as_str()),
                machine.authored_target.as_ref().map(|target| target.as_str()),
                machine.target_family_interface,
                machine.purpose,
                machine.supply_mode,
                machine.body_status,
                self.declared_at(machine.symbol),
            ));
            return Err(refusal);
        }
        if machine.supply_mode != source_declarations::MachineSupplyMode::CheckedBody {
            return unserved("supply mode other than a checked body");
        }
        if machine.purpose == MachinePurpose::ProviderDefaults {
            return unserved("provider-default purpose");
        }
        if !machine.body_is_present || machine.body_status != MachineBodyStatus::Complete {
            return unserved("no complete body");
        }
        if machine.structural_type_equations_pending {
            return unserved("pending type equations");
        }
        if (machine.service_reach_is_installation_bound
            || self
                .typed
                .service_reach_rows
                .is_abstract(machine.service_reach_row))
            && self.conformer_requirement(id, machine)?.is_none()
        {
            return unserved(
                "service reach bound by an installation without a boundary requirement",
            );
        }
        // A lifetime parameter selects no type, layout or monomorphized
        // copy (lifetimes.md: "Lifetime arguments are erased regions,
        // separate from runtime generic arity"): the body is read once with
        // each parameter as a region of its own, and a call instantiates them
        // with the caller's (`regions`, `call_of`). Its binders are checked
        // as a data declaration's are.
        crate::read::places::lifetime_binders(
            id,
            &machine.lifetime_parameters,
            self.declared_at(machine.symbol),
        )?;
        // An implementation parameter binds no type and no value: the body
        // only calls through it. A value parameter (`const Units: u64`) is a
        // value of a known carrier, read as a formal no caller passes
        // (`value_binders`). A type parameter would put a value of a rigid
        // type into the lowered form, which has no row for one.
        let own_parameters = self.typed.machine_type_parameters(machine);
        let parameters = if matches!(reading, Reading::GenericEntry | Reading::Applied(_)) {
            self.generic_parameters(id, machine)?
        } else {
            own_parameters.into_iter().collect()
        };
        if own_parameters.is_empty() != machine.type_parameters.is_empty() {
            return unserved("type parameter span");
        }
        // Each refusal says which rule the parameters broke and names the
        // declaration: they are different constructs with different work
        // behind them, and one shared text sent a reader to the wrong one.
        let unserved_parameters = |what| Err(refuse_parameters(id, what, machine.name.as_str()));
        // A logical parameter selects no executable specialization. Retain its
        // erased formal when reading the body; callers still supply its proof.
        match reading {
            Reading::Closed | Reading::Implementation | Reading::Provider
                if parameters.iter().all(|parameter| {
                    matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Proof { .. }
                    )
                }) => {}
            Reading::Closed | Reading::Implementation | Reading::Provider => {
                return unserved_parameters("generic machine read without arguments");
            }
            // The storage checker carries each parameter's declared bound
            // and unknown contents through ordinary transfers and borrows.
            Reading::GenericEntry => {
                for parameter in parameters {
                    match parameter.kind {
                        crate::source_state::data::TypeParameterKind::Implementation
                        | crate::source_state::data::TypeParameterKind::Const { .. }
                        | crate::source_state::data::TypeParameterKind::Proof { .. }
                        | crate::source_state::data::TypeParameterKind::Value { .. }
                        | crate::source_state::data::TypeParameterKind::Machine {
                            contract:
                                crate::source_state::data::MachineParameterContract::Structural(_)
                                | crate::source_state::data::MachineParameterContract::Nominal { .. },
                        } => {}
                        crate::source_state::data::TypeParameterKind::Type => {}
                        _ => {
                            return unserved_parameters(
                                "parameter without a supported static contract",
                            );
                        }
                    }
                }
            }
            // Calls and finite alternatives bind the type slots only.
            // Const inputs and callable contracts retain their own positions.
            Reading::Applied(arguments) => {
                if parameters
                    .iter()
                    .filter(|parameter| {
                        parameter.kind == crate::source_state::data::TypeParameterKind::Type
                    })
                    .count()
                    != arguments.len() || parameters.iter().any(|parameter| {
                    !matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Type
                            | crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Proof { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                            | crate::source_state::data::TypeParameterKind::Machine {
                                contract: crate::source_state::data::MachineParameterContract::Structural(
                                    _
                                )
                                    | crate::source_state::data::MachineParameterContract::Nominal { .. }
                            }
                    )
                }) {
                    return unserved_parameters(
                        "application differs from its complete type and const binder roster",
                    );
                }
            }
            Reading::Alternative(arguments) => {
                if parameters
                    .iter()
                    .filter(|parameter| {
                        parameter.kind == crate::source_state::data::TypeParameterKind::Type
                    })
                    .count()
                    != arguments.len() || parameters.iter().any(|parameter| {
                    !matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Type
                            | crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Proof { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                            | crate::source_state::data::TypeParameterKind::Machine {
                                contract: crate::source_state::data::MachineParameterContract::Structural(
                                    _
                                )
                                    | crate::source_state::data::MachineParameterContract::Nominal { .. }
                            }
                    )
                }) {
                    return unserved_parameters(
                        "application differs from its complete type and const binder roster",
                    );
                }
            }
        }
        if !machine.owned_data.is_empty()
            || (!machine.conformance_bounds.is_empty() && !generic_entry)
        {
            return unserved("owned data or conformances");
        }
        // A `satisfies` clause is an obligation of the machine that states
        // it (`satisfied_requirements`); only a closed machine's is read.
        if !machine.satisfies.is_empty()
            && !matches!(
                reading,
                Reading::Closed | Reading::Implementation | Reading::Provider
            )
        {
            return unserved("`satisfies` clause on a generic machine");
        }
        if matches!(reading, Reading::Closed)
            && let Some((owner, requirement)) = self.conformer_requirement(id, machine)?
            && self
                .typed
                .trait_definition_by_symbol(owner)
                .is_some_and(|owner| owner.is_boundary)
        {
            return Err(self.boundary_conformer_call_refusal(
                id,
                machine,
                requirement.symbol,
                "closed machine body admission",
            ));
        }
        Ok(())
    }

    fn prepare_const_scope(
        &mut self,
        id: MachineId,
        machine: &Machine,
        state: &State,
        extra_scalar_binders: usize,
    ) -> Checked<PreparedFormalValues> {
        use crate::source_state::data::TypeParameterKind;

        let typed = self.typed;
        let formals = span(
            |span| typed.state_parameters.span(span),
            state.parameters,
            id,
            "parameter span",
        )?;
        let mut parameters = self.generic_parameters(id, machine)?;
        if self.mathematical && self.in_named_law(machine) {
            parameters.retain(|parameter| !self.mathematical_binder(parameter));
        }
        for parameter in &parameters {
            self.prepare_record_parameter(id, machine.symbol, parameter)?;
        }
        let binders = parameters
            .iter()
            .filter_map(|parameter| match parameter.kind {
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
                    if self.record_parameter(parameter.symbol).is_some() =>
                {
                    None
                }
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    Some((parameter.symbol, type_reference))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        // A value of mathematical data (`C: Ctx` of a theorem over a family
        // indexed by data) is no input of the machine: only the family's
        // clauses name it (`families::index_place`).
        let mut binders = binders;
        binders.retain(|(_, type_reference)| !self.names_mathematical_data(id, *type_reference));
        let mut symbols = binders
            .iter()
            .map(|(symbol, _)| *symbol)
            .collect::<Vec<_>>();
        symbols.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        if symbols.iter().any(|symbol| !symbol.is_valid())
            || symbols.windows(2).any(|pair| pair[0] == pair[1])
        {
            return Err(refuse_at(
                id,
                Unserved::Parameter("invalid or duplicate const binder"),
            ));
        }
        let (prepared, inputs) = self.const_inputs(
            id,
            formals,
            state.return_type,
            &binders,
            extra_scalar_binders,
        )?;
        self.const_scope = inputs;
        // These exact constants already have checking inputs. Retaining their
        // source binders lets nominal record headers keep symbolic extents;
        // it does not choose a size or grant executable layout.
        let mut source = (*self.source_scope).clone();
        source
            .rigid_parameters
            .extend(self.const_scope.iter().map(|binding| binding.symbol));
        self.source_scope = std::sync::Arc::new(source);
        Ok(prepared)
    }

    /// The const inputs of a bodyless requirement read rigidly: its `const`
    /// binders, as scalar formals after the authored ones, in the order
    /// `contract` gives the rigid binders. generics.md, "An extent index
    /// specifies logical shape": `[u8; Count]` under `const Count: u64` is a
    /// static extent, so a formal of that type names this input.
    fn requirement_const_inputs(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Vec<crate::read::ConstBinding>> {
        use crate::source_state::data::TypeParameterKind;

        let typed = self.typed;
        let formals = span(
            |span| typed.state_parameters.span(span),
            requirement.parameters,
            id,
            "parameter span",
        )?;
        let binders = self
            .requirement_parameters(id, requirement)?
            .iter()
            .filter_map(|parameter| match parameter.kind {
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    Some((parameter.symbol, type_reference))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        if binders.is_empty() {
            return Ok(Vec::new());
        }
        Ok(self
            .const_inputs(id, formals, requirement.return_type, &binders, 0)?
            .1)
    }

    /// The input values a signature with these formals, `const` binders and
    /// result will have, and the binders' inputs sorted by symbol. Shape
    /// preparation emits no storage, regions or types; `contract` must
    /// reproduce this exact allocation.
    fn const_inputs(
        &mut self,
        id: MachineId,
        formals: arena::RootRows<'_, StateParameter>,
        return_type: crate::source_state::types::TypeReferenceHandle,
        binders: &[(
            SymbolHandle,
            crate::source_state::types::TypeReferenceHandle,
        )],
        extra_scalar_binders: usize,
    ) -> Checked<(PreparedFormalValues, Vec<crate::read::ConstBinding>)> {
        use crate::body::FormalValueShape;

        let typed = self.typed;
        let mut scope = self.scope.clone();
        scope.sort_unstable_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()));
        let mut shapes = Vec::with_capacity(formals.len() + binders.len() + extra_scalar_binders);
        for formal in formals {
            let (shape_type, borrowed) = match formal.type_reference.is_valid().then(|| {
                typed
                    .type_reference_table
                    .type_reference(formal.type_reference)
            }) {
                Some(TypeReferenceNode::Reference { referee, .. }) => (*referee, true),
                _ => (formal.type_reference, false),
            };
            let erased = formal.relevance == language_core::BindingRelevance::Erased;
            // Erased evidence of indexed data is a witness of its own
            // (`families::evidence_witness`), as `formal` reads it.
            let declared = if erased
                && !borrowed
                && !self.mathematical
                && self.names_indexed_data(formal.type_reference)
            {
                crate::read::families::evidence_witness()
                    .declared()
                    .is_some()
            } else {
                self.declared_value_shape(id, shape_type, &scope)?
            };
            shapes.push(FormalValueShape {
                declared,
                erased,
                borrowed,
            });
        }
        for (_, type_reference) in binders {
            shapes.push(FormalValueShape {
                declared: self.declared_value_shape(id, *type_reference, &scope)?,
                erased: false,
                borrowed: false,
            });
        }
        for _ in 0..extra_scalar_binders {
            shapes.push(FormalValueShape {
                declared: true,
                erased: false,
                borrowed: false,
            });
        }
        let result = return_type.is_valid()
            && !matches!(
                typed.type_reference_table.type_reference(return_type),
                TypeReferenceNode::Unit
            );
        let result = result && self.declared_value_shape(id, return_type, &scope)?;
        let values = crate::body::formal_value_ids(shapes.iter().copied(), result);
        let mut inputs = Vec::new();
        for (position, (symbol, type_reference)) in binders.iter().enumerate() {
            // Dependent integer carriers are read after their width inputs
            // have been prepared, as before. Array extents currently require
            // a closed carrier, so only direct scalar binders enter this map.
            if !shapes[formals.len() + position].declared
                || !matches!(
                    typed.type_reference_table.type_reference(*type_reference),
                    TypeReferenceNode::Named { .. }
                )
            {
                continue;
            }
            let scalar_type = self.scalar_type(id, *type_reference)?;
            let value = values[formals.len() + position].ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Parameter("const parameter without an input identity"),
                )
            })?;
            inputs.push(crate::read::ConstBinding {
                symbol: *symbol,
                owner: id,
                value,
                scalar_type,
            });
        }
        inputs.sort_unstable_by_key(|binding| {
            (binding.symbol.arena_index(), binding.symbol.generation())
        });
        Ok((
            PreparedFormalValues {
                shapes,
                result,
                values,
            },
            inputs,
        ))
    }

    /// Unspecialized machines and requirements receive the same typed input
    /// for a static value. A structural constant occupies a place of its
    /// declared carrier just as a closed application does.
    fn static_value_binder(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
        type_reference: TypeReferenceHandle,
    ) -> Checked<ValueBinder> {
        let value_type = self.value_type(id, type_reference)?;
        if !matches!(
            value_type.scalar(),
            Some(
                semantic_vocabulary::ScalarType::Integer(_)
                    | semantic_vocabulary::ScalarType::Boolean
            )
        ) && !crate::source_state::canonical_const_carrier_is_supported(
            self.typed,
            type_reference,
        ) {
            return Err(refuse_at(
                id,
                Unserved::Parameter("value parameter without a supported static carrier"),
            ));
        }
        Ok(ValueBinder {
            symbol,
            name: self.typed.symbols.name(symbol).to_owned(),
            value_type,
        })
    }

    /// The value parameters of a generic check form's entry, in declaration
    /// order: each `const` binder with its carrier type. generics.md, "Value
    /// binders and const requirements": a `const Count: u32` binds a value
    /// that "must be statically known within the compiled specialization",
    /// so the unspecialized body knows only its carrier and what the
    /// `requires` say of it. An integer carrier and `bool` are served: each
    /// is an ordinary scalar formal of that type with no definition.
    fn value_binders(&mut self, id: MachineId, machine: &Machine) -> Checked<Vec<ValueBinder>> {
        let mut binders = Vec::new();
        for parameter in self.generic_parameters(id, machine)? {
            if self.mathematical
                && self.in_named_law(machine)
                && self.mathematical_binder(parameter)
            {
                continue;
            }
            let (crate::source_state::data::TypeParameterKind::Const { type_reference }
            | crate::source_state::data::TypeParameterKind::Value { type_reference }) =
                parameter.kind
            else {
                continue;
            };
            if !parameter.symbol.is_valid() {
                return Err(refuse_at(
                    id,
                    Unserved::Spelling("value parameter without a symbol"),
                ));
            }
            if self.record_parameter(parameter.symbol).is_some() {
                // The complete source-only schema account owns this value and its members.
                continue;
            }
            if self.names_mathematical_data(id, type_reference) {
                // As `prepare_const_scope` leaves it out.
                continue;
            }
            binders.push(self.static_value_binder(id, parameter.symbol, type_reference)?);
        }
        Ok(binders)
    }

    /// A generic body may use its own structural requirements as definitions.
    /// Each definition is read before the frame that binds its left side, so
    /// dependent definitions are installed first. Actual applications keep
    /// their supplied tuple and prove the original clause instead.
    fn assume_type_equations(&mut self, id: MachineId, machine: &Machine) -> Checked<()> {
        let typed = self.typed;
        let unavailable = |detail| refuse_at(id, Unserved::Type(detail));
        let mut definitions = Vec::with_capacity(machine.declared_type_equations.len());
        for equation in typed
            .declared_type_equations
            .span_or_empty(machine.declared_type_equations)
        {
            let Some(TypeReferenceNode::Named { symbol, .. }) =
                typed.contains_type_reference(equation.parameter).then(|| {
                    typed
                        .type_reference_table
                        .type_reference(equation.parameter)
                })
            else {
                return Err(unavailable(
                    "structural definition has no declared type binder",
                ));
            };
            let Some((_, bound)) = self.scope.iter().find(|(binder, _)| binder == symbol) else {
                return Err(unavailable(
                    "structural definition names another machine's binder",
                ));
            };
            if !typed.contains_type_reference(equation.definition) {
                return Err(unavailable("structural definition lost its retained type"));
            }
            // A finite alternative already chose this binder. Its requirement
            // still has to agree with that choice; it cannot overwrite it.
            if matches!(bound, ValueType::Rigid(_)) {
                definitions.push((*symbol, equation.definition));
            }
        }
        let key = |symbol: SymbolHandle| (symbol.generation(), symbol.arena_index());
        let mut targets = definitions
            .iter()
            .enumerate()
            .map(|(index, (symbol, _))| (key(*symbol), index))
            .collect::<Vec<_>>();
        targets.sort_unstable_by_key(|row| row.0);
        if targets.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(unavailable(
                "a structural binder has more than one definition",
            ));
        }
        let mut states = vec![0u8; definitions.len()];
        let mut order = Vec::with_capacity(definitions.len());
        let mut pending = Vec::new();
        for root in 0..definitions.len() {
            pending.push((root, false));
            while let Some((index, finishing)) = pending.pop() {
                if finishing {
                    states[index] = 2;
                    order.push(index);
                    continue;
                }
                match states[index] {
                    2 => continue,
                    1 => return Err(unavailable("structural type definitions are cyclic")),
                    _ => {}
                }
                states[index] = 1;
                pending.push((index, true));
                for symbol in crate::source_state::references::type_reference_inputs(
                    typed,
                    definitions[index].1,
                )
                .symbols
                {
                    if let Ok(position) = targets.binary_search_by_key(&key(symbol), |row| row.0) {
                        pending.push((targets[position].1, false));
                    }
                }
            }
        }
        for index in order {
            self.source_scope = self.extended_source_scope(vec![definitions[index]]);
        }
        Ok(())
    }

    fn signature(
        &mut self,
        id: MachineId,
        symbol: SymbolHandle,
        reading: &Reading,
    ) -> Checked<(Signature, MachineNames, usize, usize)> {
        let (machine, state) = self.declaration(id, symbol)?;
        self.served(id, symbol)?;
        self.machine_shape(id, machine, reading)?;
        let mut carrier_width_binders = Vec::new();
        // What each type parameter stands for while this machine is read.
        self.scope = match reading {
            Reading::Implementation if self.rigid => self.generic_scope(id, machine)?,
            Reading::Closed | Reading::Implementation | Reading::Provider => Vec::new(),
            Reading::GenericEntry => self.generic_scope(id, machine)?,
            Reading::Applied(arguments) => self
                .generic_parameters(id, machine)?
                .into_iter()
                .filter(|parameter| {
                    parameter.kind == crate::source_state::data::TypeParameterKind::Type
                })
                .map(|parameter| parameter.symbol)
                .zip(arguments.iter().copied())
                .collect(),
            Reading::Alternative(arguments) => {
                let mut scope = Vec::new();
                for ((position, parameter), argument) in self
                    .typed
                    .machine_type_parameters(machine)
                    .iter()
                    .enumerate()
                    .filter(|(_, parameter)| {
                        parameter.kind == crate::source_state::data::TypeParameterKind::Type
                    })
                    .zip(arguments.iter().copied())
                {
                    let value = match argument {
                        AlternativeValue::Value(value) => value,
                        AlternativeValue::CarrierFamily(
                            crate::read::carriers::CarrierFamily::Unbounded(sign),
                        ) => ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                            semantic_vocabulary::IntegerType::unbounded(sign),
                        )),
                        AlternativeValue::CarrierFamily(
                            crate::read::carriers::CarrierFamily::Fixed(sign),
                        ) => {
                            carrier_width_binders.push((parameter.symbol, sign));
                            ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                                semantic_vocabulary::IntegerType::unbounded(sign),
                            ))
                        }
                        AlternativeValue::CarrierFamily(
                            crate::read::carriers::CarrierFamily::Other,
                        ) => {
                            let rigid = terminal_check_tables::values::RigidType(position as u32);
                            self.rigid_carriers
                                .push((rigid, crate::read::carriers::CarrierFamily::Other.facts()));
                            ValueType::Rigid(rigid)
                        }
                    };
                    scope.push((parameter.symbol, value));
                }
                scope
            }
        };
        if matches!(reading, Reading::GenericEntry | Reading::Alternative(_))
            || (self.rigid && matches!(reading, Reading::Implementation))
        {
            self.retain_rigid_scope();
        }
        if self.scope.iter().any(|(binder, _)| !binder.is_valid()) {
            return Err(refuse_at(
                id,
                Unserved::Spelling("type parameter without a symbol"),
            ));
        }
        self.read_theorem_parameters(id, machine)?;
        if matches!(reading, Reading::GenericEntry | Reading::Alternative(_)) {
            // Definition arguments belong to this preceding scope. Keep their
            // const binders and carrier-family type binders here before adding
            // any definition frame; actual scalar input identities are still
            // allocated by const_inputs.
            let mut source = (*self.source_scope).clone();
            source.rigid_parameters.extend(
                self.typed
                    .machine_type_parameters(machine)
                    .iter()
                    .filter_map(|parameter| {
                        matches!(
                            parameter.kind,
                            crate::source_state::data::TypeParameterKind::Const { .. }
                                | crate::source_state::data::TypeParameterKind::Value { .. }
                        )
                        .then_some(parameter.symbol)
                    }),
            );
            if let Reading::Alternative(arguments) = reading {
                source.rigid_parameters.extend(
                    self.typed
                        .machine_type_parameters(machine)
                        .iter()
                        .filter(|parameter| {
                            parameter.kind == crate::source_state::data::TypeParameterKind::Type
                        })
                        .zip(arguments.iter())
                        .filter_map(|(parameter, argument)| {
                            matches!(argument, AlternativeValue::CarrierFamily(_))
                                .then_some(parameter.symbol)
                        }),
                );
            }
            self.source_scope = std::sync::Arc::new(source);
            self.assume_type_equations(id, machine)?;
        }
        // A generic check form's requirements are what its body may assume
        // of its rigid type parameters' carrier families; every other
        // machine's requirements over them are obligations.
        self.premise_reading = matches!(reading, Reading::GenericEntry);
        if self.premise_reading {
            let mut requirements = Vec::new();
            for contract in span(
                |span| self.typed.signature_contracts.span(span),
                machine.contracts,
                id,
                "contract span",
            )? {
                if contract.kind == SignatureContractKind::Requires {
                    for fact in span(
                        |span| self.typed.proof_facts.span(span),
                        contract.facts,
                        id,
                        "fact span",
                    )? {
                        if let crate::source_state::domain::ProofFact::Expression(expression) = fact
                        {
                            requirements.push(*expression);
                        }
                    }
                }
            }
            self.assume_premises(id, &requirements)?;
        }
        // A dependent carrier needs its width's real input identity before
        // either its formal or result type can be read. Shape preparation
        // emits no storage, regions or types; the one ordinary read below
        // must reproduce this exact allocation.
        let prepared = if matches!(
            reading,
            Reading::GenericEntry | Reading::Alternative(_) | Reading::Applied(_)
        ) || (self.rigid && matches!(reading, Reading::Implementation))
        {
            Some(self.prepare_const_scope(id, machine, state, carrier_width_binders.len())?)
        } else {
            None
        };
        let mut binders = if prepared.is_some() {
            self.value_binders(id, machine)?
        } else {
            Vec::new()
        };
        let mut synthetic_width_values = Vec::with_capacity(carrier_width_binders.len());
        if !carrier_width_binders.is_empty()
            && let Some(prepared) = &prepared
        {
            let width_scalar = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::width_binder(),
            );
            let start = prepared.values.len() - carrier_width_binders.len();
            for (index, ((param_symbol, sign), width_slot)) in carrier_width_binders
                .iter()
                .zip(&prepared.values[start..])
                .enumerate()
            {
                let width_value = width_slot.ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Parameter("carrier family width without an input identity"),
                    )
                })?;
                if let Some((_, bound)) = self
                    .scope
                    .iter_mut()
                    .find(|(binder, _)| binder == param_symbol)
                {
                    *bound = ValueType::plain(semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::parameterized(
                            *sign,
                            semantic_vocabulary::WidthParameter {
                                owner: id,
                                value: width_value,
                            },
                        ),
                    ));
                }
                binders.push(ValueBinder {
                    symbol: SymbolHandle::invalid(),
                    name: format!("__carrier_width_{index}"),
                    value_type: ValueType::plain(width_scalar),
                });
                synthetic_width_values.push(width_value);
            }
        }
        if matches!(reading, Reading::GenericEntry | Reading::Alternative(_)) {
            // Equality does not establish the formation of either operand.
            // Read each definition through ordinary storage/type formation
            // before its identity can simplify the written requirement.
            for equation in self
                .typed
                .declared_type_equations
                .span_or_empty(machine.declared_type_equations)
            {
                let value = self.value_type(id, equation.definition)?;
                if let TypeReferenceNode::Named { symbol, .. } = self
                    .typed
                    .type_reference_table
                    .type_reference(equation.parameter)
                    && let Some((_, bound)) =
                        self.scope.iter_mut().find(|(binder, _)| binder == symbol)
                    && matches!(bound, ValueType::Rigid(_))
                {
                    *bound = value;
                }
            }
        }
        if !self.contracts_restate_formal_domains(state) {
            return Err(refuse_at(id, Unserved::Contract("contracts on a state")));
        }
        // A theorem over indexed data is read from its own body
        // (`families`), not as a body of lets and one value.
        self.reading_template = (self.mathematical_template(machine)
            && !self.is_family_theorem(machine))
        .then_some(machine.symbol);
        // A theorem over a family indexed by data states its contract over
        // values that are no formals of it: the mathematical signature
        // reads that contract from the theorem (`families`), and the
        // machine's own signature states nothing.
        let contracts = if self.mathematical
            && (self.named_law_clause(machine).is_some()
                || (self.is_family_theorem(machine) && self.has_data_values(id, machine)))
        {
            arena::HandleSpan::empty()
        } else {
            machine.contracts
        };
        let read = self.contract(
            id,
            state.symbol,
            state.parameters,
            state.return_type,
            contracts,
            Declarer::Machine {
                declares_no_crash_route: machine.declares_no_crash_route,
                is_public: machine.is_public,
            },
            &binders,
            &[],
        );
        self.reading_template = None;
        let (mut signature, mut names) = read?;
        if !synthetic_width_values.is_empty() {
            let width_integer = semantic_vocabulary::IntegerType::width_binder();
            let width_scalar = semantic_vocabulary::ScalarType::Integer(width_integer);
            // Prepend width positivity before formal domain predicates and
            // authored `requires` so contract term formation can rely on
            // `0 < width` when proving literal fit at parameterized widths.
            let mut prefix = Vec::with_capacity(synthetic_width_values.len());
            for width_value in &synthetic_width_values {
                prefix.push(semantic_vocabulary::Proposition::LessThan(
                    semantic_vocabulary::ScalarTerm::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(0),
                        scalar_type: width_integer,
                    },
                    semantic_vocabulary::ScalarTerm::value(*width_value, width_scalar),
                ));
            }
            signature.requires.splice(0..0, prefix);
            names.requires.splice(
                0..0,
                std::iter::repeat_with(crate::ClauseText::default)
                    .take(synthetic_width_values.len()),
            );
        }
        if prepared
            .as_ref()
            .is_some_and(|prepared| !prepared.matches(&signature))
        {
            return Err(refuse_at(
                id,
                Unserved::Machine("dependent signature differs from its prepared input shapes"),
            ));
        }
        // A private omission requests inference; public omission and an
        // explicitly written false promise that the effect is absent.
        let bound =
            |allowed, written: bool| (machine.is_public || written || allowed).then_some(allowed);
        signature.operational = crate::body::OperationalCeilings {
            suspension: bound(
                machine.suspends,
                !machine.suspends_keyword_source_spans.is_empty(),
            ),
            blocking: bound(
                machine.blocks,
                !machine.blocks_keyword_source_spans.is_empty(),
            ),
        };

        signature.termination = self.termination(id, machine)?;
        self.with_member_conformance(machine.symbol, |program| {
            program.inherit_requirement_contract(id, machine, &mut signature, &mut names)
        })?;
        // A machine's header clauses belong to the machine declaration; its
        // formals belong to its one state, which `contract` was given.
        signature.reaches = self.reach_ceiling(id, machine.symbol, machine.service_reach_row)?;
        signature.invokes = self.entry_ceiling(
            id,
            self.typed.machine_invokes(machine),
            span(
                |span| self.typed.state_parameters.span(span),
                state.parameters,
                id,
                "entry parameter span",
            )?,
            false,
        )?;
        // Diagnostics name the declaration the author wrote, not a clone
        // stage 04 generated from it.
        let authored = crate::template_of(self.typed, symbol)
            .and_then(|template| self.typed.machine_by_symbol(template))
            .unwrap_or(machine);
        names.machine = authored.name.as_str().to_owned();
        names.declared = self
            .typed
            .symbols
            .symbol_provenance_source_span(authored.symbol);
        names.state = state.name.as_str().to_owned();
        if (matches!(reading, Reading::Closed | Reading::Provider)
            || matches!(reading, Reading::Applied(_)) && self.unapplied_map_body(symbol))
            && let Some((owner, requirement)) = self.conformer_requirement(id, machine)?
        {
            let arguments = self.conformer_value_arguments(id, machine, requirement)?;
            // The requirement's clauses name the rows of this member's
            // implementation, as the member's own clauses do.
            let (routed, routed_names) = self
                .with_member_conformance(machine.symbol, |program| {
                    program.requirement_signature(id, requirement, &arguments)
                })?;
            self.same_conformer_shape(id, &signature, &routed, machine.symbol)?;
            self.retain_requirement_policy(id, requirement, machine.symbol)?;
            // There is one executable entry: its caller-facing contract is
            // the requirement's. The member's own clauses remain owed by
            // the independent root-scoped conformance witness.
            // Calls expose the requirement's contracts. The independent
            // witness checks the member under its own contract; abstract
            // reach additionally needs the selected installation below.
            // The member's own guarantees still reach the other members of
            // its implementation (`RealizedGuarantee`).
            if !signature.ensures.is_empty()
                && !self
                    .realized_ensures
                    .iter()
                    .any(|(member, _)| *member == machine.symbol)
            {
                self.realized_ensures
                    .push((machine.symbol, signature.ensures.clone()));
            }
            signature.requires = routed.requires;
            signature.ensures = routed.ensures;
            signature.membership_requires = routed.membership_requires;
            signature.membership_ensures = routed.membership_ensures;
            signature.content_ensures = routed.content_ensures;
            names.requires = routed_names.requires;
            names.ensures = routed_names.ensures;
            // A requirement's written reach is a ceiling on admitted
            // implementations (`effects.md`, `conformances.md`). The member
            // keeps its own authored ceiling or inferred body reach, and the
            // conformance witness checks that it fits within `routed.reaches`.
            // Boundary calls still publish the slot's requirement ceiling on
            // `BoundaryMachineDeclaration`, never a narrower provider body.
            signature.invokes = routed.invokes;
            signature.operational = routed.operational;
            signature.termination = routed.termination;
            if !matches!(routed.crashes, CrashCeiling::Inferred) {
                signature.crashes = routed.crashes;
            }
            let witness = crate::ConformanceWitness {
                declaring_trait: owner,
                requirement: requirement.symbol,
                implementation: machine.symbol,
                value_arguments: arguments,
            };
            if !self.conformance_witnesses.contains(&witness) {
                self.conformance_witnesses.push(witness);
            }
        }
        Ok((
            signature,
            names,
            binders.len(),
            synthetic_width_values.len(),
        ))
    }

    /// The one requirement that owns this body. A reference row owns no
    /// body and supplies no context here. Both source spellings therefore
    /// share the same advertised entry and the same root-only body check.
    pub(in crate::read) fn conformer_requirement(
        &self,
        id: MachineId,
        machine: &'t Machine,
    ) -> Checked<Option<(SymbolHandle, &'t StateSignature)>> {
        let typed = self.typed;
        // A mathematical declaration has no executable entry for a requirement
        // to replace. The signature reads the requirement at the trait's
        // actual arguments and states its law beside the machine's own
        // (`signature::satisfaction`).
        if self.mathematical {
            return Ok(None);
        }
        // Name the conformer: the refusal is raised before its signature is read.
        let unserved = |what| {
            self.read_failure_at(
                refuse_at(id, Unserved::Machine(what)),
                machine.symbol,
                "the requirement it satisfies",
            )
        };
        let context = match self.declared_requirement_origin(id, machine)? {
            Some(context) => context,
            None => {
                let authored = typed.lifetime_declaration_owner(machine.symbol);
                if authored.is_valid() && authored != machine.symbol {
                    typed
                        .validate_executable_template_symbol(authored)
                        .map_err(unserved)?;
                }
                let Some((_, row)) = typed.owned_conformance_realization(authored) else {
                    return Ok(None);
                };
                // The typed capture, when present, fixes the owning map's
                // exact application. The template's generic check instead
                // retains its own lexical telescope as a rigid scope.
                let scope = typed
                    .machine_conformance_requirement_scope(
                        machine.symbol,
                        row.declaring_trait,
                        row.requirement,
                    )
                    .map_err(unserved)?
                    .ok_or_else(|| unserved("conformer lost its exact owning application"))?;
                let public_method =
                    self.provider_method_requirement(id, machine.symbol, row.requirement)?;
                if public_method.is_some_and(|method| {
                    !typed.requirement_application_matches_contract_scope(method.symbol, &scope)
                }) {
                    return Err(unserved(
                        "the selected method belongs to another trait application",
                    ));
                }
                let requirement = public_method
                    .or_else(|| typed.applied_callable_signature(&scope, row.requirement))
                    .or_else(|| {
                        (scope.substitutions.is_empty()
                            && scope.declaration.lifetime_parameters.is_empty())
                        .then(|| {
                            typed.trait_machine_signature_by_symbol(
                                scope.declaration,
                                row.requirement,
                            )
                        })
                        .flatten()
                    })
                    .ok_or_else(|| unserved("conformer lost its prepared owning requirement"))?;
                let Some([entry]) = typed.machine_states(machine).as_array() else {
                    return Err(unserved("conformer without one owned entry state"));
                };
                if !typed.instantiated_machine_state_matches(
                    machine.symbol,
                    authored,
                    row.realization_state,
                    entry.symbol,
                ) {
                    return Err(unserved("conformer disagrees with its exact owning row"));
                }
                (row.declaring_trait, requirement)
            }
        };
        let (owner, requirement) = context;
        let definition = self
            .typed
            .trait_definition_by_symbol(owner)
            .ok_or_else(|| unserved("conformer lost its originating trait declaration"))?;
        self.requirement_termination(id, requirement)?;
        // A parent edge leaves the requirement's own contract as declared;
        // its application is judged with the trait (`served_trait_header`).
        if !definition.conformance_bounds.is_empty()
            || crate::read::subjects::served_trait_header(typed, definition).is_err()
        {
            return Err(unserved(
                "declared requirement needs its complete trait application",
            ));
        }
        if machine.is_public && !definition.is_public {
            return Err(unserved("conformer is more visible than its requirement"));
        }
        Ok(Some(context))
    }

    fn declared_requirement_origin(
        &self,
        id: MachineId,
        machine: &'t Machine,
    ) -> Checked<Option<(SymbolHandle, &'t StateSignature)>> {
        if machine.satisfies.is_empty() {
            return Ok(None);
        }
        // Name the conformer: the refusal is raised before its signature is read.
        let unserved = |what| {
            self.read_failure_at(
                refuse_at(id, Unserved::Machine(what)),
                machine.symbol,
                "the requirement it satisfies",
            )
        };
        let Some([edge]) = self.typed.machine_trait_conformances(machine).as_array() else {
            return Err(unserved(
                "conformer without exactly one declared requirement",
            ));
        };
        if edge.external_binding.is_some()
            || edge.external_binding_source_span.is_some()
            || edge.via_expression.is_valid()
            || edge.alias.is_some()
        {
            return Err(unserved(
                "declared requirement with external supply or an alias",
            ));
        }
        let typed = self.typed;
        let Some(crate::source_state::machine::SatisfiedDeclaration::Trait {
            definition,
            requirement,
        }) = crate::source_state::machine::resolve_satisfied_declaration(typed, machine, edge)
        else {
            return Err(unserved(
                "declared edge without one exact trait requirement",
            ));
        };
        if edge.requirement_symbol != requirement.symbol || edge.symbol != definition.symbol {
            return Err(unserved(
                "declared requirement identity differs from its resolved edge",
            ));
        }
        if let Some((_, row)) = self.typed.owned_conformance_realization(machine.symbol)
            && (row.declaring_trait != definition.symbol || row.requirement != requirement.symbol)
        {
            return Err(unserved(
                "inline and declared edges name different requirements",
            ));
        }
        let scope =
            crate::source_state::trait_definition::AppliedTraitScope::from_machine_conformance(
                typed, machine, edge,
            )
            .ok_or_else(|| unserved("declared edge lost its trait application"))?;
        let header = if scope.keeps_declared_signatures(typed) {
            requirement
        } else {
            typed
                .closed_requirement_in_scope(&scope, requirement.symbol)
                .ok_or_else(|| {
                    unserved("declared edge lost its prepared requirement application")
                })?
        };
        Ok(Some((definition.symbol, header)))
    }

    fn same_conformer_shape(
        &mut self,
        id: MachineId,
        body: &Signature,
        required: &Signature,
        machine: SymbolHandle,
    ) -> Checked<()> {
        // Distinct declarations own distinct lifetime binders. Compare the
        // supplied signature after instantiating it in the requirement's
        // regions, for both inherited clauses and the advertised entry.
        if !self.same_signature(id, required, body, machine)? || body.erased != required.erased {
            return Err(refuse_at(
                id,
                Unserved::Typing("member signature differs from its requirement's"),
            ));
        }
        Ok(())
    }

    /// An owning body inherits missing logical clauses and progress from
    /// its requirement. A selection row supplies no body context
    /// (conformances.md, "Binding a machine to a requirement"). Logical
    /// clauses retain formal positions; progress is owed by the actual body.
    /// Written clauses still owe refinement, and omitted operational
    /// ceilings retain their separate inference rules.
    fn inherit_requirement_contract(
        &mut self,
        id: MachineId,
        machine: &'t Machine,
        signature: &mut Signature,
        names: &mut MachineNames,
    ) -> Checked<()> {
        let Some((_, requirement)) = self.conformer_requirement(id, machine)? else {
            return Ok(());
        };
        if matches!(signature.termination, Termination::Silent) {
            signature.termination = self.requirement_termination(id, requirement)?;
        }
        let clauses = span(
            |span| self.typed.signature_contracts.span(span),
            machine.contracts,
            id,
            "contract span",
        )?;
        let authored = |kind| {
            clauses
                .iter()
                .any(|clause| clause.kind == kind && clause.keyword_source_span.is_some())
        };
        let requires = !authored(SignatureContractKind::Requires);
        let ensures = !authored(SignatureContractKind::Ensures);
        if !requires && !ensures {
            return Ok(());
        }
        let (inherited, inherited_names) = if self.rigid && self.is_generic_template(machine) {
            // The requirement is applied by this machine's implementation and
            // names its binders; its view is read for this machine.
            let owner = self
                .unapplied_map_body(machine.symbol)
                .then_some(machine.symbol)
                .or(self.signature_view_owner);
            let outer = std::mem::replace(&mut self.signature_view_owner, owner);
            let read = self.with_method_parameters(id, machine, requirement, |program| {
                program.applied_requirement_signature(id, requirement, RequirementValues::Rigid)
            });
            self.signature_view_owner = outer;
            read?
        } else {
            let arguments = self.conformer_value_arguments(id, machine, requirement)?;
            self.requirement_signature(id, requirement, &arguments)?
        };
        self.same_conformer_shape(id, signature, &inherited, machine.symbol)?;
        if requires {
            // Implicit formal-domain obligations remain alongside inherited
            // inputs. Canonicalization may merge an obligation both declare.
            signature
                .membership_requires
                .extend(inherited.membership_requires);
            let mut clauses = std::mem::take(&mut signature.requires);
            clauses.extend(inherited.requires);
            let mut texts = std::mem::take(&mut names.requires);
            texts.extend(inherited_names.requires);
            signature.requires = canonical::clauses(clauses.clone(), Repeated::Merge, id)?;
            names.requires = signature
                .requires
                .iter()
                .map(|clause| {
                    let position = clauses.iter().position(|candidate| candidate == clause);
                    position
                        .and_then(|position| texts.get(position).cloned())
                        .unwrap_or_default()
                })
                .collect();
        }
        if ensures {
            signature
                .membership_ensures
                .extend(inherited.membership_ensures);
            signature.content_ensures.extend(inherited.content_ensures);
            for (position, clause) in inherited.ensures.into_iter().enumerate() {
                if !signature.ensures.contains(&clause) {
                    signature.ensures.push(clause);
                    names.ensures.push(
                        inherited_names
                            .ensures
                            .get(position)
                            .cloned()
                            .unwrap_or_default(),
                    );
                }
            }
        }
        Ok(())
    }

    /// Reuse the generated member's exact invocation bindings when advertising
    /// its public requirement. The two declarations have distinct binder IDs;
    /// their ordered, carrier-checked telescope supplies the correspondence.
    fn conformer_value_arguments(
        &self,
        id: MachineId,
        machine: &Machine,
        requirement: &StateSignature,
    ) -> Checked<Vec<semantic_vocabulary::ScalarTerm>> {
        let required = self.requirement_binders(id, requirement)?;
        if required.is_empty() {
            return Ok(Vec::new());
        }
        let unserved = |what| refuse_at(id, Unserved::Machine(what));
        let application = self
            .typed
            .machine_instantiation(machine.symbol)
            .map_err(unserved)?
            .ok_or_else(|| unserved("member lost its exact value application"))?;
        let template = self.required_machine(id, application.template(), "member template")?;
        let parameters = self.typed.machine_callable_parameters(template);
        let binders = self.value_binder_correspondence(id, &required, (&parameters).into())?;
        let binding = application.binding_application();
        if !self
            .typed
            .expression_table
            .static_machine_application_is_valid(binding)
            || self
                .typed
                .expression_table
                .static_machine_application(binding)
                .binding_declaration
                != template.symbol
        {
            return Err(unserved(
                "member application belongs to another declaration",
            ));
        }
        self.bound_scalar_values(id, &binders, binding)
    }

    pub(in crate::read) fn value_binder_correspondence(
        &self,
        id: MachineId,
        required: &[(SymbolHandle, semantic_vocabulary::ScalarType)],
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    ) -> Checked<Vec<(SymbolHandle, semantic_vocabulary::ScalarType)>> {
        let unserved = |what| refuse_at(id, Unserved::Machine(what));
        if parameters.len() != required.len() {
            return Err(unserved(
                "member and requirement have different value telescopes",
            ));
        }
        let mut binders = Vec::with_capacity(required.len());
        for (parameter, &(_, expected)) in parameters.iter().zip(required) {
            let (crate::source_state::data::TypeParameterKind::Const { type_reference }
            | crate::source_state::data::TypeParameterKind::Value { type_reference }) =
                parameter.kind
            else {
                return Err(unserved(
                    "member invocation parameter is not a static value",
                ));
            };
            if self.scalar_type(id, type_reference)? != expected {
                return Err(unserved("member value parameter has another carrier"));
            }
            binders.push((parameter.symbol, expected));
        }
        Ok(binders)
    }

    /// A generic provider checks its public method at every argument of the
    /// enclosing implementation. Those values are inputs to both sides of
    /// the refinement check, before the method's own static parameters.
    fn requirement_parameters(
        &self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Vec<&'t crate::source_state::data::TypeParameter>> {
        use crate::source_state::data::TypeParameterKind;
        let typed = self.typed;
        let own = typed
            .data_type_parameters
            .span_or_empty(requirement.type_parameters);
        if own.is_empty() != requirement.type_parameters.is_empty() {
            return Err(refuse_at(id, Unserved::Machine("type parameter span")));
        }
        let mut parameters = Vec::new();
        if self.rigid
            && let Some((owner, row)) = self
                .signature_view_owner
                .and_then(|member| typed.owned_conformance_realization(member))
            && row.requirement == requirement.symbol
        {
            parameters.extend(
                typed
                    .conformance_type_parameters(owner)
                    .into_iter()
                    .filter(|parameter| matches!(parameter.kind, TypeParameterKind::Const { .. })),
            );
        }
        parameters.extend(own);
        Ok(parameters)
    }

    /// The value parameters of a trait requirement, in declaration order,
    /// each with its carrier. The type scope holds the type parameters.
    fn requirement_value_sources(
        &self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Vec<(SymbolHandle, TypeReferenceHandle)>> {
        let unserved = |what| Err(refuse_at(id, Unserved::Machine(what)));
        let parameters = self.requirement_parameters(id, requirement)?;
        let mut binders = Vec::with_capacity(parameters.len());
        for parameter in parameters {
            if parameter.kind == crate::source_state::data::TypeParameterKind::Type
                && self
                    .scope
                    .iter()
                    .any(|(binder, _)| *binder == parameter.symbol)
            {
                continue;
            }
            if let crate::source_state::data::TypeParameterKind::Machine { contract } =
                &parameter.kind
                && ((self.rigid
                    && self.requirement_headers.iter().any(|(origin, _)| {
                        *origin == RequirementHeaderOrigin::CallableParameter(parameter.symbol)
                    }))
                    || (self.reading_schema
                        && self
                            .typed
                            .machine_parameter_contract_view(contract)
                            .is_some()))
            {
                continue;
            }
            if parameter.bounds != crate::source_state::data::DataProperties::default() {
                return unserved("requirement value parameter eligibility");
            }
            let (crate::source_state::data::TypeParameterKind::Const { type_reference }
            | crate::source_state::data::TypeParameterKind::Value { type_reference }) =
                parameter.kind
            else {
                return Err(refuse_parameters(
                    id,
                    "requirement parameter that is not a value",
                    requirement.name.as_str(),
                ));
            };
            if !self
                .typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(parameter.symbol)
            {
                return Err(refuse_at(
                    id,
                    Unserved::Spelling("value parameter without a symbol"),
                ));
            }
            binders.push((parameter.symbol, type_reference));
        }
        Ok(binders)
    }

    fn rigid_requirement_binders(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Vec<ValueBinder>> {
        self.requirement_value_sources(id, requirement)?
            .into_iter()
            .map(|(symbol, source)| self.static_value_binder(id, symbol, source))
            .collect()
    }

    pub(in crate::read) fn requirement_binders(
        &self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Vec<(SymbolHandle, semantic_vocabulary::ScalarType)>> {
        self.requirement_value_sources(id, requirement)?
            .into_iter()
            .map(|(symbol, source)| {
                let scalar = self.scalar_type(id, source)?;
                if !matches!(
                    scalar,
                    semantic_vocabulary::ScalarType::Integer(_)
                        | semantic_vocabulary::ScalarType::Boolean
                ) {
                    return Err(refuse_at(
                        id,
                        Unserved::Parameter("value parameter that is not an integer or a Boolean"),
                    ));
                }
                Ok((symbol, scalar))
            })
            .collect()
    }

    /// A trait requirement's signature and contract. The typed trees hold a
    /// requirement as a bare signature, not as a machine. `arguments` are
    /// the literals of its value parameters, in declaration order: its
    /// clauses are read with each binder standing for its literal, so the
    /// contract is the one a call with those static arguments is held to.
    pub(in crate::read) fn requirement_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<(Signature, MachineNames)> {
        let (signature, names) = self.declared_requirement_signature(id, requirement, arguments)?;
        Ok((signature, names))
    }

    /// An observation uses the ordinary declaration's full contract. Catalog
    /// custody fixes its meaning, while its actual formal still owes normal
    /// shared-loan formation at each call.
    pub(in crate::read) fn byte_observation_signature(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<Signature> {
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(target),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, target);
        let read = self.read_byte_observation_signature(id, target);
        self.lifetime_owner = owner;
        self.elision = elision;
        read
    }

    fn read_byte_observation_signature(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<Signature> {
        use language_core::sealed_intrinsics::CompilerPrimitive;
        let unavailable = |detail| refuse_at(id, Unserved::Call(detail));
        let Some((CompilerPrimitive::ByteObservation(_), _schema)) = self
            .typed
            .compiler_primitive_schema(target)
            .map_err(|_| unavailable("byte observation has no complete authenticated schema"))?
        else {
            return Err(unavailable("byte observation has no exact catalog custody"));
        };
        self.served(id, target)?;
        let (machine, state) = self.declaration(id, target)?;
        if !machine.is_public
            || machine.interface_exposure != crate::declaration_selection::AuthoredDeclarationSelectionExposure::PublicInterface
            || machine.purpose != MachinePurpose::Runtime
            || machine.spelling.is_some()
            || machine.type_parameters != arena::HandleSpan::empty()
            || machine.lifetime_parameters.len() != 1
            || machine.admitted_same_stack_bytes != 0
            || machine.assembly_target_requirement != language_core::inline_assembly::AsmTargetApplicability::Any
            || !machine.suspends_keyword_source_spans.is_empty()
            || !machine.blocks_keyword_source_spans.is_empty()
            || !state.statement_nodes.is_empty() || !state.contracts.is_empty()
            || self.typed.state_parameters(state).iter().any(|formal|
                formal.is_const || formal.is_mutable
                || formal.relevance != language_core::BindingRelevance::Relevant)
        {
            return Err(unavailable("byte observation has another static, operational or entry contract"));
        }
        let signature = self.pure_primitive_contract(id, machine, state)?;
        let valid_parameter = match signature.parameters.as_slice() {
            [ValueType::Record(record, qualification, _)] if qualification.domains.is_empty() => {
                matches!(
                    self.data_type(id, *record)?.shape,
                    crate::body::StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                        }
                    )
                )
            }
            _ => false,
        };
        let input_region = crate::read::regions::Region::Parameter(
            crate::source_state::type_identity::LifetimeParameterIdentity {
                declaration: machine.symbol,
                ordinal: 0,
            },
        );
        if !valid_parameter
            || signature.borrowed.len() != 1
            || signature.borrowed[0].position != 0
            || signature.borrowed[0].access != language_core::ReferenceAccess::Shared
            || signature.borrowed[0].referent != crate::body::BorrowedReferent::Slice
            || self.region_tuple(signature.borrowed[0].regions) != [input_region]
            || self.region_tuple(signature.parameters[0].regions()) != [input_region]
            || !signature.erased.is_empty()
            || signature.result != Some(ValueType::plain(semantic_vocabulary::ScalarType::Boolean))
            || !signature.requires.is_empty()
            || !signature.ensures.is_empty()
            || signature.crashes != CrashCeiling::DeclaredNone
            || signature.reaches != crate::Ceiling::Authored(Vec::new())
            || signature.invokes != crate::Ceiling::Authored(Vec::new())
            || signature.termination != Termination::Promised
            || signature.ranking.is_some()
            || machine.suspends
            || machine.blocks
        {
            return Err(unavailable(
                "byte observation differs from its complete pure byte-view contract",
            ));
        }
        Ok(signature)
    }

    fn pure_primitive_contract_with(
        &mut self,
        id: MachineId,
        machine: &Machine,
        state: &State,
        bound: &[(SymbolHandle, semantic_vocabulary::ScalarTerm)],
    ) -> Checked<Signature> {
        let (mut signature, _) = self.contract(
            id,
            machine.symbol,
            state.parameters,
            state.return_type,
            machine.contracts,
            Declarer::Machine {
                declares_no_crash_route: machine.declares_no_crash_route,
                is_public: machine.is_public,
            },
            &[],
            bound,
        )?;
        signature.termination = self.termination(id, machine)?;
        signature.reaches = self.reach_ceiling(id, machine.symbol, machine.service_reach_row)?;
        signature.invokes = self.entry_ceiling(
            id,
            self.typed.machine_invokes(machine),
            self.typed.state_parameters(state),
            true,
        )?;
        signature.operational = crate::body::OperationalCeilings {
            suspension: Some(machine.suspends),
            blocking: Some(machine.blocks),
        };
        Ok(signature)
    }

    fn pure_primitive_contract(
        &mut self,
        id: MachineId,
        machine: &Machine,
        state: &State,
    ) -> Checked<Signature> {
        self.pure_primitive_contract_with(id, machine, state, &[])
    }

    pub(in crate::read) fn packed_integer_signature(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
        immediates: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<(
        language_core::sealed_intrinsics::PackedIntegerPrimitive,
        Signature,
    )> {
        use language_core::sealed_intrinsics::CompilerPrimitive;
        let unavailable = |detail| refuse_at(id, Unserved::Call(detail));
        let Some((CompilerPrimitive::PackedInteger(primitive), _schema)) = self
            .typed
            .compiler_primitive_schema(target)
            .map_err(|_| unavailable("packed operation has no complete authenticated schema"))?
        else {
            return Err(unavailable("packed operation has no exact catalog custody"));
        };
        if immediates.len() != primitive.immediates() {
            return Err(unavailable("packed operation immediate count mismatch"));
        }
        self.served(id, target)?;
        let (machine, state) = self.declaration(id, target)?;
        let type_parameters = self.typed.machine_type_parameters(machine);
        if type_parameters.len() != immediates.len() {
            return Err(unavailable("packed operation header parameter mismatch"));
        }
        let bound: Vec<_> = type_parameters
            .iter()
            .zip(immediates.iter().cloned())
            .map(|(parameter, term)| (parameter.symbol, term))
            .collect();
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(target),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, target);
        let read = self.pure_primitive_contract_with(id, machine, state, &bound);
        self.lifetime_owner = owner;
        self.elision = elision;
        let signature = read?;
        let inputs = primitive.inputs();
        let all_record_params = signature.parameters.len() == inputs
            && signature
                .parameters
                .iter()
                .all(|param| matches!(param, ValueType::Record(..)));
        let same_inputs = inputs != 2 || signature.parameters[0] == signature.parameters[1];
        let result_ok = matches!(signature.result, Some(ValueType::Record(..)));
        if !all_record_params
            || !same_inputs
            || !result_ok
            || signature.borrowed.len() != inputs
            || !signature
                .borrowed
                .iter()
                .enumerate()
                .all(|(position, formal)| {
                    formal.position == position
                        && formal.access == language_core::ReferenceAccess::Shared
                        && formal.referent == crate::body::BorrowedReferent::Value
                })
            || !signature.erased.is_empty()
            || signature.requires.len() > primitive.immediates()
            || !signature.ensures.is_empty()
            || signature.crashes != CrashCeiling::DeclaredNone
            || signature.reaches != crate::Ceiling::Authored(Vec::new())
            || signature.invokes != crate::Ceiling::Authored(Vec::new())
            || signature.termination != Termination::Promised
            || signature.ranking.is_some()
            || machine.suspends
            || machine.blocks
        {
            return Err(unavailable(
                "packed operation lost its shared arrays, owned result or pure contract",
            ));
        }
        Ok((primitive, signature))
    }

    pub(in crate::read) fn packed_integer_requirement(
        &mut self,
        caller: MachineId,
        target: SymbolHandle,
    ) -> Checked<MachineId> {
        use crate::source_state::data::TypeParameterKind;
        use language_core::sealed_intrinsics::CompilerPrimitive;
        let unavailable = |detail| refuse_at(caller, Unserved::Call(detail));
        let Some((CompilerPrimitive::PackedInteger(primitive), _)) = self
            .typed
            .compiler_primitive_schema(target)
            .map_err(|_| unavailable("packed operation has no complete authenticated schema"))?
        else {
            return Err(unavailable("packed operation has no exact catalog custody"));
        };
        let origin = RequirementHeaderOrigin::Declared(target);
        for &(known, id) in &self.requirement_headers {
            if known == origin
                && self.symbols.get(id) == Some(&target)
                && let Some(row) = self.machine_context(id)
                && row.value_arguments.is_empty()
                && row.value_parameters == primitive.immediates()
                && row.scope == self.scope
                && row.source_scope == self.source_scope
            {
                return Ok(id);
            }
        }
        let id = self.read_row(target, |program, id| {
            let row_unavailable = |detail| refuse_at(id, Unserved::Call(detail));
            let Some((CompilerPrimitive::PackedInteger(primitive), _)) = program
                .typed
                .compiler_primitive_schema(target)
                .map_err(|_| {
                    row_unavailable("packed operation has no complete authenticated schema")
                })?
            else {
                return Err(row_unavailable(
                    "packed operation has no exact catalog custody",
                ));
            };
            program.served(id, target)?;
            let (machine, state) = program.declaration(id, target)?;
            let type_parameters = program.typed.machine_type_parameters(machine);
            if type_parameters.len() != primitive.immediates() {
                return Err(row_unavailable(
                    "packed operation header parameter mismatch",
                ));
            }
            let mut rigid = Vec::with_capacity(type_parameters.len());
            for parameter in &type_parameters {
                if parameter.bounds != crate::source_state::data::DataProperties::default() {
                    return Err(row_unavailable("packed operation parameter has bounds"));
                }
                let (TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference }) = parameter.kind
                else {
                    return Err(row_unavailable(
                        "packed operation parameter must be a constant",
                    ));
                };
                let scalar_type = program.scalar_type(id, type_reference)?;
                let semantic_vocabulary::ScalarType::Integer(int_type) = scalar_type else {
                    return Err(row_unavailable(
                        "packed operation constant parameter must be an integer",
                    ));
                };
                if int_type.sign() != semantic_vocabulary::IntegerSign::Unsigned
                    || int_type.bits() != Some(64)
                    || int_type.is_address()
                {
                    return Err(row_unavailable(
                        "packed operation constant parameter must be u64",
                    ));
                }
                rigid.push(ValueBinder {
                    symbol: parameter.symbol,
                    name: program.typed.symbols.name(parameter.symbol).to_owned(),
                    value_type: ValueType::Scalar(scalar_type, Qualification::NONE),
                });
            }
            let elision = std::mem::replace(
                &mut program.elision,
                crate::read::regions::Elision::Inputs(target),
            );
            let owner = std::mem::replace(&mut program.lifetime_owner, target);
            let read = program.contract(
                id,
                machine.symbol,
                state.parameters,
                state.return_type,
                machine.contracts,
                Declarer::Machine {
                    declares_no_crash_route: machine.declares_no_crash_route,
                    is_public: machine.is_public,
                },
                &rigid,
                &[],
            );
            program.lifetime_owner = owner;
            program.elision = elision;
            let (mut signature, names) = read?;
            signature.termination = program.termination(id, machine)?;
            signature.reaches =
                program.reach_ceiling(id, machine.symbol, machine.service_reach_row)?;
            signature.invokes = program.entry_ceiling(
                id,
                program.typed.machine_invokes(machine),
                program.typed.state_parameters(state),
                true,
            )?;
            signature.operational = crate::body::OperationalCeilings {
                suspension: Some(machine.suspends),
                blocking: Some(machine.blocks),
            };
            let inputs = primitive.inputs();
            let all_record_params = signature.parameters.len() == inputs + rigid.len()
                && signature.parameters[..inputs]
                    .iter()
                    .all(|param| matches!(param, ValueType::Record(..)));
            let same_inputs = inputs != 2 || signature.parameters[0] == signature.parameters[1];
            let result_ok = matches!(signature.result, Some(ValueType::Record(..)));
            if !all_record_params
                || !same_inputs
                || !result_ok
                || signature.borrowed.len() != inputs
                || !signature
                    .borrowed
                    .iter()
                    .enumerate()
                    .all(|(position, formal)| {
                        formal.position == position
                            && formal.access == language_core::ReferenceAccess::Shared
                            && formal.referent == crate::body::BorrowedReferent::Value
                    })
                || !signature.erased.is_empty()
                || signature.requires.len() > rigid.len()
                || !signature.ensures.is_empty()
                || signature.crashes != CrashCeiling::DeclaredNone
                || signature.reaches != crate::Ceiling::Authored(Vec::new())
                || signature.invokes != crate::Ceiling::Authored(Vec::new())
                || signature.termination != Termination::Promised
                || signature.ranking.is_some()
                || machine.suspends
                || machine.blocks
            {
                return Err(row_unavailable(
                    "packed operation lost its shared arrays, owned result or pure contract",
                ));
            }
            program.retain_pure_requirement_policy(id)?;
            program.admitted_declarations.include(target);
            program
                .generic_binders
                .extend(type_parameters.iter().map(|parameter| parameter.symbol));
            Ok(MachineRow {
                signature,
                context: MachineContext {
                    names,
                    value_parameters: rigid.len(),
                    value_arguments: Vec::new(),
                    scope: program.scope.clone(),
                    source_scope: program.source_scope.clone(),
                    const_scope: Vec::new(),
                    ..Default::default()
                },
            })
        })?;
        self.requirements.push(id);
        self.requirement_headers.push((origin, id));
        Ok(id)
    }

    /// Core's authenticated numeric catalog supplies its exact pure contract.
    /// The receiver independently checks this same contract and all declared
    /// source coordinates; selecting it here grants no target realization.
    pub(in crate::read) fn numeric_primitive_signature(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<Signature> {
        let unavailable = |detail| refuse_at(id, Unserved::Call(detail));
        if self.typed.symbols.sealed_intrinsic(target)
            != Some(language_core::sealed_intrinsics::SealedIntrinsic::FloatOperationRequirement)
        {
            return Err(unavailable(
                "numeric primitive has no exact catalog custody",
            ));
        }
        let requirement =
            crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirement::by_symbol(
                self.typed, target,
            )
            .ok_or_else(|| unavailable("numeric primitive has no complete declaration"))?;
        let meaning = self
            .typed
            .numeric_intrinsic_execution(target)
            .ok_or_else(|| unavailable("numeric primitive has no closed semantic meaning"))?;
        let ensures =
            terminal_semantics::numeric_primitives::ensures(meaning).map_err(unavailable)?;
        let parameters = requirement
            .parameters
            .iter()
            .map(|formal| {
                let (value_type, erased, borrowed) = self.formal(id, formal)?;
                if erased || borrowed.is_some() || formal.is_const || formal.is_mutable {
                    return Err(unavailable("numeric primitive has a noncanonical formal"));
                }
                Ok(value_type)
            })
            .collect::<Checked<Vec<_>>>()?;
        let result = self.result_type(id, requirement.return_type)?;
        let expected = meaning
            .signature()
            .ok_or_else(|| unavailable("numeric primitive has no scalar signature"))?;
        let expected_operand = semantic_vocabulary::ScalarType::from_numeric_type(expected.operand)
            .ok_or_else(|| unavailable("numeric primitive has no scalar operand"))?;
        let expected_result = terminal_semantics::numeric_primitives::result_scalar_type(meaning)
            .map_err(unavailable)?;
        let qualification = match terminal_semantics::numeric_primitives::result_policy(meaning)
            .map_err(unavailable)?
        {
            None => Qualification::NONE,
            Some(domain) => {
                Qualification::of_policy(crate::body::Policy::of_domain(domain).ok_or_else(
                    || unavailable("numeric primitive has an unsupported result policy"),
                )?)
            }
        };
        if parameters.len() != expected.operand_count
            || parameters
                .iter()
                .any(|parameter| *parameter != ValueType::plain(expected_operand))
            || result != Some(ValueType::Scalar(expected_result, qualification))
        {
            return Err(unavailable(
                "numeric primitive differs from its canonical scalar signature",
            ));
        }
        let signature = Signature {
            operational: crate::body::OperationalCeilings {
                suspension: Some(false),
                blocking: Some(false),
            },
            parameters,
            erased: Vec::new(),
            borrowed: Vec::new(),
            result,
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            content_ensures: Vec::new(),
            requires: terminal_semantics::numeric_primitives::requires(meaning)
                .map_err(unavailable)?,
            ensures,
            crashes: {
                let mut routes = terminal_semantics::numeric_primitives::crash_routes(meaning)
                    .map_err(unavailable)?;
                for route in &mut routes {
                    for guard in &mut route.alternatives {
                        if let CrashRouteGuard::Predicate(predicate) = guard {
                            *predicate = CrashPredicateTerm::new(canonical::canonical_clause(
                                predicate.proposition().clone(),
                                id,
                            )?);
                        }
                    }
                }
                if routes.is_empty() {
                    CrashCeiling::DeclaredNone
                } else {
                    CrashCeiling::Authored(routes)
                }
            },
            reaches: crate::Ceiling::Authored(Vec::new()),
            invokes: crate::Ceiling::Authored(Vec::new()),
            termination: Termination::Promised,
            ranking: None,
        };
        self.numeric_contract_sources(id, &requirement, &signature)?;
        Ok(signature)
    }

    /// Read the types, logical clauses and ceilings of a requirement.
    /// Boundary publication retains its suspension and blocking flags on the
    /// checked declaration, and an actual call still owes their proof. Other
    /// consumers use the same operational ceilings on their callable contract.
    pub(in crate::read) fn declared_requirement_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: &[semantic_vocabulary::ScalarTerm],
    ) -> Checked<(Signature, MachineNames)> {
        self.callable_signature(
            id,
            requirement,
            RequirementValues::Bound(arguments),
            Declarer::Requirement {
                declares_no_crash_route: requirement.declares_no_crash_route,
            },
        )
    }

    pub(in crate::read) fn runtime_callable_signature(
        &mut self,
        id: MachineId,
        signature: &'t StateSignature,
    ) -> Checked<(Signature, MachineNames)> {
        self.admitted_declarations.include(signature.symbol);
        self.callable_signature(
            id,
            signature,
            RequirementValues::Bound(&[]),
            Declarer::RuntimeCallable {
                declares_no_crash_route: signature.declares_no_crash_route,
            },
        )
    }

    /// Boundary omission rules belong to its published interface. Its
    /// operational header is authenticated by the boundary reader.
    pub(in crate::read) fn boundary_signature(
        &mut self,
        id: MachineId,
        signature: &StateSignature,
    ) -> Checked<(Signature, MachineNames)> {
        self.callable_signature(
            id,
            signature,
            RequirementValues::Bound(&[]),
            Declarer::Boundary {
                declares_no_crash_route: signature.declares_no_crash_route,
            },
        )
    }

    /// Type-check a requirement in its exact declaration or applied scope.
    /// Abstract borrowed carriers stay logical and are never physical headers.
    pub(in crate::read) fn static_requirement_signature(
        &mut self,
        id: MachineId,
        signature: &StateSignature,
        scope: crate::read::traits::RequirementTypeScope,
        is_boundary: bool,
        abstract_schema: bool,
    ) -> Checked<Signature> {
        if (!abstract_schema && !signature.type_parameters.is_empty())
            || !signature.conformance_bounds.is_empty()
            || (is_boundary && signature.is_default)
            || !signature.native_callback_parameters.is_empty()
        {
            return Err(refuse_at(
                id,
                Unserved::Declaration(
                    "static requirement with unrepresented binders, defaults or callbacks",
                ),
            ));
        }
        let reading_schema = std::mem::replace(&mut self.reading_schema, abstract_schema);
        let binders = if abstract_schema {
            match self.rigid_requirement_binders(id, signature) {
                Ok(binders) => binders,
                Err(error) => {
                    self.reading_schema = reading_schema;
                    return Err(error);
                }
            }
        } else {
            Vec::new()
        };
        // The schema retains these binders as its own logical formals below.
        // Reading that metadata must preserve the executable closure's scope;
        // a standalone generic check form owns its binders in generic_trait.
        let outer = std::mem::replace(&mut self.scope, scope.values);
        let outer_source = std::mem::replace(&mut self.source_scope, scope.source);
        let declared = if abstract_schema {
            Declarer::Schema {
                declares_no_crash_route: signature.declares_no_crash_route,
                is_boundary,
            }
        } else if is_boundary {
            Declarer::Boundary {
                declares_no_crash_route: signature.declares_no_crash_route,
            }
        } else {
            Declarer::Requirement {
                declares_no_crash_route: signature.declares_no_crash_route,
            }
        };
        let previous_elisions = self
            .elided_lifetimes
            .iter_mut()
            .find(|(owner, _)| *owner == signature.symbol)
            .map(|(_, count)| std::mem::replace(count, 0));
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(signature.symbol),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, signature.symbol);
        let result = self.contract(
            id,
            signature.symbol,
            signature.parameters,
            signature.return_type,
            signature.contracts,
            declared,
            &binders,
            &[],
        );
        self.lifetime_owner = owner;
        self.elision = elision;
        self.reading_schema = reading_schema;
        self.scope = outer;
        self.source_scope = outer_source;
        if let Some((_, count)) = self
            .elided_lifetimes
            .iter_mut()
            .find(|(owner, _)| *owner == signature.symbol)
        {
            *count = (*count).max(previous_elisions.unwrap_or(0));
        }
        let (mut lowered, _) = result?;
        self.complete_callable_signature(id, signature, &mut lowered)?;
        Ok(lowered)
    }

    /// Read a required callback header for refinement without registering an
    /// abstract call target in the executable closure.
    pub(in crate::read) fn callback_requirement_signature(
        &mut self,
        id: MachineId,
        signature: &StateSignature,
    ) -> Checked<Signature> {
        self.applied_requirement_signature(id, signature, RequirementValues::Bound(&[]))
            .map(|(signature, _)| signature)
    }

    pub(in crate::read) fn applied_requirement_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: RequirementValues<'_>,
    ) -> Checked<(Signature, MachineNames)> {
        self.callable_signature(
            id,
            requirement,
            arguments,
            Declarer::Requirement {
                declares_no_crash_route: requirement.declares_no_crash_route,
            },
        )
    }

    /// Machine requirements and stored callable types share one signature
    /// reader. Their different omission and borrowing rules stay explicit.
    fn callable_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: RequirementValues<'_>,
        declared: Declarer,
    ) -> Checked<(Signature, MachineNames)> {
        // These are the declaration's parameters, not a new family whenever
        // another call reads its header. Each invocation later substitutes
        // them with its own actual regions (`call_of`).
        let previous_elisions = self
            .elided_lifetimes
            .iter_mut()
            .find(|(owner, _)| *owner == requirement.symbol)
            .map(|(_, count)| std::mem::replace(count, 0));
        let elision = std::mem::replace(
            &mut self.elision,
            crate::read::regions::Elision::Inputs(requirement.symbol),
        );
        let owner = std::mem::replace(&mut self.lifetime_owner, requirement.symbol);
        let read = self.read_callable_signature(id, requirement, arguments, declared);
        self.lifetime_owner = owner;
        self.elision = elision;
        if let Some((_, count)) = self
            .elided_lifetimes
            .iter_mut()
            .find(|(owner, _)| *owner == requirement.symbol)
        {
            *count = (*count).max(previous_elisions.unwrap_or(0));
        }
        let (mut signature, names) = read?;
        self.complete_callable_signature(id, requirement, &mut signature)?;
        Ok((signature, names))
    }

    // Every bodyless signature uses its own invocation row. Omission closes
    // that row to no synchronous entry; it does not request body inference.
    fn complete_callable_signature(
        &mut self,
        id: MachineId,
        source: &StateSignature,
        signature: &mut Signature,
    ) -> Checked<()> {
        signature.reaches = self.reach_ceiling(id, source.symbol, source.service_reach_row)?;
        signature.invokes = self.entry_ceiling(
            id,
            self.typed.state_signature_invokes(source),
            span(
                |span| self.typed.state_parameters.span(span),
                source.parameters,
                id,
                "callable parameter span",
            )?,
            true,
        )?;
        signature.operational = crate::body::OperationalCeilings {
            suspension: Some(source.suspends),
            blocking: Some(source.blocks),
        };
        signature.termination = self.requirement_termination(id, source)?;
        self.retain_signature_view(source);
        Ok(())
    }

    fn retain_signature_view(&mut self, signature: &StateSignature) {
        self.admitted_declarations.include(signature.symbol);
        let owner = self.signature_view_owner.unwrap_or(signature.symbol);
        if !self
            .admitted_signature_views
            .iter()
            .zip(&self.admitted_signature_view_owners)
            .any(|(retained, reader)| retained == signature && *reader == owner)
        {
            self.admitted_signature_views.push(signature.clone());
            self.admitted_signature_view_owners.push(owner);
        }
    }

    fn read_callable_signature(
        &mut self,
        id: MachineId,
        requirement: &StateSignature,
        arguments: RequirementValues<'_>,
        declared: Declarer,
    ) -> Checked<(Signature, MachineNames)> {
        self.served(id, requirement.symbol)?;
        let unserved = |what| Err(refuse_at(id, Unserved::Machine(what)));
        if let Some(closed) = self
            .typed
            .closed_requirement_application(requirement.symbol)
        {
            use crate::source_state::static_operand_binding::{Stop, type_argument_meets_bounds};
            if closed.invocation_contract_parameters.len() != closed.local_arguments.len() {
                return unserved("closed requirement lost one or more arguments");
            }
            for (parameter, actual) in closed
                .invocation_contract_parameters
                .iter()
                .zip(closed.local_arguments.iter())
            {
                if parameter.bounds == crate::source_state::data::DataProperties::default() {
                    continue;
                }
                let Some(reference) = actual.static_operand().filter(|_| {
                    parameter.kind == crate::source_state::data::TypeParameterKind::Type
                }) else {
                    return unserved(
                        "a bounded requirement parameter needs a static type argument",
                    );
                };
                type_argument_meets_bounds(self.typed, parameter, reference).map_err(|reason| {
                    match reason {
                        Stop::Rejected(detail) => {
                            crate::reject(id, self.declared_at(requirement.symbol), detail)
                        }
                        Stop::Unserved(reason) => crate::read::unavailable(id, reason),
                        Stop::Defect(reason) => crate::read::unavailable(id, reason),
                    }
                })?;
            }
        }
        // Named lifetimes belong to this declaration just as elided inputs
        // do. The shared contract reader retains their regions; each call
        // instantiates them and signature refinement checks their relations.
        // Reading that relation supplies neither backing nor a result loan.
        if !requirement.conformance_bounds.is_empty() {
            return Err(refuse_parameters(
                id,
                "requirement with conformance bounds",
                requirement.name.as_str(),
            ));
        }
        let (rigid, bound) = match arguments {
            RequirementValues::Bound(arguments) => {
                let binders = self.requirement_binders(id, requirement)?;
                if binders.len() != arguments.len()
                    || binders
                        .iter()
                        .zip(arguments)
                        .any(|((_, scalar_type), value)| value.scalar_type() != *scalar_type)
                {
                    return unserved("value arguments that are not the requirement's parameters");
                }
                (
                    Vec::new(),
                    binders
                        .iter()
                        .map(|(symbol, _)| *symbol)
                        .zip(arguments.iter().cloned())
                        .collect::<Vec<_>>(),
                )
            }
            RequirementValues::Rigid => {
                (self.rigid_requirement_binders(id, requirement)?, Vec::new())
            }
        };
        if !requirement.native_callback_parameters.is_empty()
            || (requirement.is_default
                && !self
                    .typed
                    .trait_machine_signature(requirement.symbol)
                    .is_some_and(|(owner, _)| !owner.is_boundary))
        {
            return unserved("default or native-callback requirement");
        }
        // A rigid reading keeps each `const` binder as this machine's input,
        // so a formal sized by one (`items: @[u8; Count]`) names that input.
        let inputs = if rigid.is_empty() {
            Vec::new()
        } else {
            self.requirement_const_inputs(id, requirement)?
        };
        // A free machine owns its effects and application. Its entry owns the
        // reserved result in its clauses, just as for a machine with a body.
        let clause_owner = match self.typed.machine_by_symbol(requirement.symbol) {
            Some(machine) if machine.has_bodyless_signature() => {
                let Some([entry]) = self.typed.machine_states(machine).as_array() else {
                    return unserved("bodyless machine contract without its unique entry");
                };
                entry.symbol
            }
            _ => requirement.symbol,
        };
        let outer = std::mem::replace(&mut self.const_scope, inputs);
        let read = self.contract(
            id,
            clause_owner,
            requirement.parameters,
            requirement.return_type,
            requirement.contracts,
            declared,
            &rigid,
            &bound,
        );
        self.const_scope = outer;
        let (signature, mut names) = read?;
        names.machine = requirement.name.as_str().to_owned();
        names.declared = self
            .typed
            .symbols
            .symbol_provenance_source_span(requirement.symbol);
        Ok((signature, names))
    }

    /// The formals, result and clauses of one callable. `owner` is the
    /// symbol its reserved `result` is recorded against. `declared` says
    /// whose clauses they are, for what an absent `crashes` row means.
    /// `binders` are the value parameters a generic check form leaves rigid:
    /// each is a scalar formal after the authored ones, which a clause names
    /// by the binder's symbol like any formal. `bound` are the value
    /// parameters this reading has bound to literals instead.
    fn contract(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        formals: arena::HandleSpan<StateParameter>,
        return_type: crate::source_state::types::TypeReferenceHandle,
        contracts: arena::HandleSpan<crate::source_state::signature::SignatureContract>,
        declared: Declarer,
        binders: &[ValueBinder],
        bound: &[(SymbolHandle, semantic_vocabulary::ScalarTerm)],
    ) -> Checked<(Signature, MachineNames)> {
        let typed = self.typed;
        let formals = span(
            |span| typed.state_parameters.span(span),
            formals,
            id,
            "parameter span",
        )?;
        let contracts = span(
            |span| typed.signature_contracts.span(span),
            contracts,
            id,
            "contract span",
        )?;
        let outer_calls = self.reading_clause_calls.replace(Vec::new());
        let outer_phase = std::mem::replace(&mut self.clause_at_completion, false);
        let outer_premises = std::mem::take(&mut self.enclosing_requires);
        let read = self.contract_parts(
            id,
            owner,
            formals,
            return_type,
            contracts,
            declared,
            binders,
            bound,
        );
        self.enclosing_requires = outer_premises;
        self.clause_at_completion = outer_phase;
        let calls = std::mem::replace(&mut self.reading_clause_calls, outer_calls)
            .expect("reading a signature opened a clause scope");
        let (signature, names) = read?;
        if !calls.is_empty() {
            self.clause_applications
                .push((id, signature.clone(), calls));
        }
        Ok((signature, names))
    }

    pub(in crate::read) fn contract_parts(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        formals: arena::RootRows<'_, StateParameter>,
        return_type: crate::source_state::types::TypeReferenceHandle,
        contracts: arena::RootRows<'_, crate::source_state::signature::SignatureContract>,
        declared: Declarer,
        binders: &[ValueBinder],
        bound: &[(SymbolHandle, semantic_vocabulary::ScalarTerm)],
    ) -> Checked<(Signature, MachineNames)> {
        let typed = self.typed;
        let mut parameters = Vec::with_capacity(formals.len());
        let mut erased = Vec::new();
        let mut borrowed = Vec::new();
        let mut slots = Vec::with_capacity(formals.len());
        for (position, formal) in formals.iter().enumerate() {
            let (value_type, is_erased, reference) = self.formal(id, formal)?;
            parameters.push(value_type);
            if is_erased {
                erased.push(position);
            }
            let access = reference.as_ref().map(|reference| reference.access);
            let borrowed_regions = reference
                .as_ref()
                .map_or(crate::body::Regions::NONE, |reference| reference.regions);
            if let Some(reference) = reference {
                borrowed.push(crate::body::Borrowed {
                    position,
                    ..reference
                });
            }
            slots.push(Slot {
                symbol: formal.symbol,
                value_type,
                // Retain the declared working-binding mode. Contract scalar
                // names use their immutable input ValueIds regardless of it.
                assignable: mutable_formal(formal, access),
                homed: false,
                erased: is_erased,
                borrowed: access,
                borrowed_regions,
            });
        }
        for binder in binders {
            let value_type = binder.value_type;
            parameters.push(value_type);
            slots.push(Slot {
                symbol: binder.symbol,
                value_type,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            });
        }
        // An elided lifetime in the result is the one its inputs carry
        // (`regions::Elision::Result`).
        let inputs = self.elision;
        if let crate::read::regions::Elision::Inputs(owner) = inputs {
            self.elision = crate::read::regions::Elision::Result(owner);
        }
        let result = self.result_type(id, return_type);
        self.elision = inputs;
        let result = result?;
        let values = crate::body::formal_values(
            slots
                .iter()
                .map(|slot| (slot.value_type, slot.erased, slot.borrowed.is_some())),
            result,
        );
        // The result pseudo-value is the value right after the scalar
        // formals (`Signature::result`), owned by the machine's one state:
        // stage 02 records the entry state as the owner of a machine
        // contract's reserved `result`.
        let scalar_formals = slots
            .iter()
            .filter(|slot| {
                slot.value_type.declared().is_some() && !slot.erased && slot.borrowed.is_none()
            })
            .count();
        let result_value = ValueId::new(scalar_formals as u64 + 1)
            .ok_or_else(|| refuse_at(id, Unserved::Contract("result identity")))?;
        // Requirements and crash guards describe invocation entry, so they
        // observe the inputs, a formal's fields and elements included;
        // guarantees choose owned inputs or borrowed completion storage in
        // the shared clause binding.
        // A bodyless machine owns its signature and reach, but its entry
        // owns the reserved result, just as it does for a machine with a body.
        let result_owner = if let Some(machine) = self.typed.machine_by_symbol(owner) {
            let Some([entry]) = self.typed.machine_states(machine).as_array() else {
                return Err(refuse_at(
                    id,
                    Unserved::Contract("machine result needs one entry"),
                ));
            };
            entry.symbol
        } else {
            owner
        };
        let required = ClauseScope {
            slots: &slots,
            values: &values,
            bound,
            owner: result_owner,
            result: ResultTerm::Absent("result in an entry clause"),
            subject: None,
            formal_fields: true,
            logical: None,
        };
        let exit = ClauseScope {
            formal_fields: true,
            result: match result {
                // Keep the result's qualification until an operator or cast
                // consumes it, just as for an input or a field.
                Some(ValueType::Scalar(scalar_type, qualification)) => {
                    ResultTerm::Named(result_value, scalar_type, qualification)
                }
                // A returned field belongs to the declared result root,
                // allocated after the structural formals by lowering.
                Some(value_type @ ValueType::Record(_, _, _)) => ResultTerm::Structural(
                    crate::read::contracts::formal_place(id, &slots, slots.len())?,
                    value_type,
                ),
                Some(ValueType::Rigid(_)) => ResultTerm::Absent("result of a rigid type"),
                None => ResultTerm::Absent("result of a Unit machine"),
            },
            logical: None,
            ..required
        };
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut membership_requires = Vec::new();
        let mut membership_ensures = Vec::new();
        let mut content_ensures = Vec::new();
        let mut requires_text = Vec::new();
        let mut ensures_text = Vec::new();
        let mut routes = Vec::new();
        let mut crash_clauses = false;
        for contract in contracts {
            if contract.binding.is_some() {
                return Err(refuse_at(id, Unserved::Contract("result binding")));
            }
            let facts = span(
                |span| typed.proof_facts.span(span),
                contract.facts,
                id,
                "fact span",
            )?;
            match contract.kind {
                // A literal `true` asks nothing of a caller and promises
                // nothing, so it adds no hypothesis. A written `requires`
                // still fixes the complete input contract; the declaration
                // marker is read separately by `private_input_contracts`.
                // So does a clause closed type equations decide as true:
                // `requires T == u32 || T == u64` in the machine generated
                // for `u32`.
                SignatureContractKind::Requires => {
                    for fact in facts {
                        if self.typed.fact_restates_formal_domain(formals, fact) {
                            continue;
                        }
                        // A clause calling a machine may rely on the clauses
                        // before it: every caller establishes them all, in
                        // order, so the called machine's own preconditions
                        // hold where its body is read.
                        let saved_requires =
                            std::mem::replace(&mut self.enclosing_requires, requires.clone());
                        let read =
                            if let crate::source_state::domain::ProofFact::Membership(membership) =
                                fact
                            {
                                self.runtime_membership(id, &required, membership).map(
                                    |(premise, clause)| {
                                        membership_requires.extend(premise);
                                        clause
                                    },
                                )
                            } else {
                                self.contract_clause(id, &required, fact, true)
                            };
                        self.enclosing_requires = saved_requires;
                        if let Some((clause, text)) = read? {
                            requires.push(clause);
                            requires_text.push(text);
                        }
                    }
                }
                SignatureContractKind::Ensures => {
                    let saved_requires =
                        std::mem::replace(&mut self.enclosing_requires, requires.clone());
                    let outer_phase = std::mem::replace(&mut self.clause_at_completion, true);
                    let read_ensures = (|| -> Checked<()> {
                        for fact in facts {
                            if let Some(equation) = self.content_equation(id, &exit, fact)? {
                                content_ensures.push(equation);
                                continue;
                            }
                            if let crate::source_state::domain::ProofFact::Membership(membership) =
                                fact
                            {
                                let (membership, clause) =
                                    self.runtime_membership(id, &exit, membership)?;
                                if let Some(membership) = membership {
                                    membership_ensures.push(membership);
                                }
                                if let Some((clause, text)) = clause {
                                    ensures.push(clause);
                                    ensures_text.push(text);
                                }
                                continue;
                            }
                            if let Some((clause, text)) =
                                self.contract_clause(id, &exit, fact, false)?
                            {
                                ensures.push(clause);
                                ensures_text.push(text);
                            }
                        }
                        Ok(())
                    })();
                    self.enclosing_requires = saved_requires;
                    self.clause_at_completion = outer_phase;
                    read_ensures?;
                }
                SignatureContractKind::EnsuresForResultCase { .. } => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("outcome-specific ensures"),
                    ));
                }
                // effects.md, "Guarded crashes": "Each `crashes` clause names
                // one cause (`Trap` or `Abort`); its route guards are
                // alternatives, and an empty route list means `true`." Route
                // guards describe invocation entry (calls_and_outcomes.md,
                // "Call contracts"), so they read the inputs as a `requires`
                // does and cannot name `result`.
                SignatureContractKind::Crashes { cause } => {
                    crash_clauses = true;
                    let cause = crash_cause(cause);
                    if facts.is_empty() {
                        routes.push((cause, CrashRouteGuard::Truth));
                    }
                    for fact in facts {
                        let guard = self.clause(id, &required, self.fact(id, fact)?)?;
                        routes.push((
                            cause,
                            CrashRouteGuard::Predicate(CrashPredicateTerm::new(guard)),
                        ));
                    }
                }
            }
        }
        // A formal or a result in a domain with predicates states them as
        // entry clauses and guarantees (`predicates`); a clause the
        // callable also wrote itself is stated once.
        let domains = self.signature_predicates(
            id,
            &required,
            &exit,
            result.map(|result| (result, result_value)),
        )?;
        for (clause, text) in domains.requires {
            if !requires.contains(&clause) {
                requires.push(clause);
                requires_text.push(text);
            }
        }
        for (clause, text) in domains.ensures {
            if !ensures.contains(&clause) {
                ensures.push(clause);
                ensures_text.push(text);
            }
        }
        // A runtime-indexed record formal or result ties its erased value-index
        // fields to the application's actual arguments at entry and return.
        for (position, formal) in formals.iter().enumerate() {
            let slot = &slots[position];
            let ValueType::Record(record, _, _) = slot.value_type else {
                continue;
            };
            if slot.erased || self.record_value_indices(id, record)?.is_empty() {
                continue;
            }
            let reference = match self
                .typed
                .type_reference_table
                .type_reference(formal.type_reference)
            {
                TypeReferenceNode::Reference { referee, .. } if slot.borrowed.is_some() => *referee,
                _ => formal.type_reference,
            };
            let root = crate::read::contracts::formal_place(id, &slots, position)?;
            for clause in
                self.field_value_index_clauses(id, &required, root, &[], record, reference)?
            {
                if !requires.contains(&clause) {
                    requires.push(clause);
                    requires_text.push(crate::ClauseText::default());
                }
            }
            if slot.borrowed == Some(language_core::ReferenceAccess::Mutable) {
                for clause in
                    self.field_value_index_clauses(id, &exit, root, &[], record, reference)?
                {
                    if !ensures.contains(&clause) {
                        ensures.push(clause);
                        ensures_text.push(crate::ClauseText::default());
                    }
                }
            }
        }
        if let Some(ValueType::Record(record, _, _)) = result
            && !self.record_value_indices(id, record)?.is_empty()
            && let ResultTerm::Structural(root, _) = exit.result
        {
            for clause in
                self.field_value_index_clauses(id, &exit, root, &[], record, return_type)?
            {
                if !ensures.contains(&clause) {
                    ensures.push(clause);
                    ensures_text.push(crate::ClauseText::default());
                }
            }
        }
        // effects.md: "On a public checked body omitted `crashes` means no
        // crash route, exactly as `crashes none`. Private checked bodies may
        // omit any of the three to request inference." An authored
        // `crashes none` leaves no contract row; the typed trees record it
        // as `declares_no_crash_route`, so it is told from an omission by
        // that fact and never by the missing rows.
        let declares_none = match declared {
            Declarer::Machine {
                declares_no_crash_route,
                ..
            }
            | Declarer::Requirement {
                declares_no_crash_route,
            }
            | Declarer::RuntimeCallable {
                declares_no_crash_route,
            }
            | Declarer::Boundary {
                declares_no_crash_route,
            }
            | Declarer::Schema {
                declares_no_crash_route,
                ..
            } => declares_no_crash_route,
        };
        let crashes = match (declared, crash_clauses) {
            _ if declares_none && !crash_clauses => CrashCeiling::DeclaredNone,
            // Stage 01 rejects this header; refused here too rather than
            // trusted to have been.
            _ if declares_none => {
                return Err(refuse_at(
                    id,
                    Unserved::Contract("`crashes none` beside a `crashes Cause` clause"),
                ));
            }
            (_, true)
            | (
                Declarer::Machine {
                    is_public: true, ..
                },
                false,
            )
            | (Declarer::Boundary { .. }, false)
            | (
                Declarer::Schema {
                    is_boundary: true, ..
                },
                false,
            ) => CrashCeiling::Authored(canonical::routes(routes)),
            (Declarer::Machine { .. }, false) => CrashCeiling::Inferred,
            // generics.md, "Requirements and conformance evidence": on a
            // bodyless requirement "omitted `crashes` defers to its published
            // routes", the selected member's, while `crashes none` admits
            // only crash-free members.
            (Declarer::Requirement { .. }, false)
            | (
                Declarer::Schema {
                    is_boundary: false, ..
                },
                false,
            ) => CrashCeiling::Inferred,
            (Declarer::RuntimeCallable { .. }, false) => {
                return Err(refuse_at(
                    id,
                    Unserved::Contract("runtime callable with an open crash ceiling"),
                ));
            }
        };
        let authored = requires.clone();
        let requires = canonical::clauses(requires, Repeated::Merge, id)?;
        // Each clause's text follows it into canonical order. A repeated
        // clause was refused above, so each canonical clause is exactly one
        // authored clause.
        let requires_text = requires
            .iter()
            .map(|clause| {
                authored
                    .iter()
                    .position(|candidate| candidate == clause)
                    .and_then(|position| requires_text.get(position).cloned())
                    .unwrap_or_default()
            })
            .collect();
        if let Some(machine) = self.reading_template.take() {
            let body = self.template_body(id, &required, machine)?;
            self.template_bodies.push((id, body));
        }
        let names = MachineNames {
            formals: formals
                .iter()
                .map(|formal| formal.name.as_str().to_owned())
                .chain(binders.iter().map(|binder| binder.name.clone()))
                .collect(),
            requires: requires_text,
            ensures: ensures_text,
            ..MachineNames::default()
        };
        Ok((
            Signature {
                operational: Default::default(),
                parameters,
                erased,
                borrowed,
                result,
                membership_requires,
                membership_ensures,
                content_ensures,
                requires,
                ensures,
                reaches: crate::Ceiling::Inferred,
                // The declaration's own reader states this axis: a machine
                // and a requirement keep their `invokes` rows in different
                // tables and read omission differently.
                invokes: crate::Ceiling::Inferred,
                crashes,
                // A requirement's termination is its selected member's to
                // keep; a machine's is read from its plan by its caller.
                termination: Termination::Silent,
                ranking: None,
            },
            names,
        ))
    }

    /// A requirement publishes its authored promise even when the selected
    /// body omits the clause (termination.md). Conditional promises need
    /// their actual premise evidence; existing body checks prove a bare promise.
    fn requirement_termination(
        &self,
        id: MachineId,
        requirement: &StateSignature,
    ) -> Checked<Termination> {
        match &requirement.termination_guarantee {
            TerminationGuarantee::NoGuarantee => Ok(Termination::Silent),
            TerminationGuarantee::Terminates { premises } if premises.is_empty() => {
                Ok(Termination::Promised)
            }
            TerminationGuarantee::Terminates { .. } => Err(refuse_at(
                id,
                Unserved::Contract("requirement termination needs its actual progress premises"),
            )),
        }
    }

    /// Read only the published promise here. The body reader retains the
    /// separately resolved private witness after its formal slots exist.
    fn termination(&self, id: MachineId, machine: &Machine) -> Checked<Termination> {
        let plan = &machine.termination_plan;
        let promised = match &plan.interface {
            TerminationInterface::InternalDerived
            | TerminationInterface::Published(TerminationGuarantee::NoGuarantee) => false,
            TerminationInterface::Published(TerminationGuarantee::Terminates { premises }) => {
                // termination.md, "Opaque progress profiles": a premise
                // attaches a provider's progress profile to a subject.
                if !premises.is_empty() {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("termination under a progress premise"),
                    ));
                }
                true
            }
        };
        Ok(if promised {
            Termination::Promised
        } else {
            Termination::Silent
        })
    }

    /// Whether a clause states nothing: it is the Boolean literal `true`,
    /// or static type propositions decide it as true (`clause_truth`).
    ///
    /// A `requires` conjunct they decide as false is rejected: the type
    /// arguments are outside what the declaration admits (generics.md,
    /// "Integer carrier constraints": "Failure rejects the domain
    /// application"), whatever value is given. A generic check form's own
    /// premise decided false, and a guarantee decided false, are refused:
    /// the machine could never be entered or return, and nothing about its
    /// body would mean anything.
    ///
    /// A conjunct left open by a rigid type parameter is an obligation the
    /// generic body calling with it does not establish: its own premises
    /// (`assume_premises`) do not say it. It is rejected, a distinct
    /// obligation from any value predicate beside it. A generic check form's
    /// own premise left open is one `assume_premises` could not take, and is
    /// refused by name.
    pub(in crate::read) fn states_nothing(
        &self,
        id: MachineId,
        expression: crate::source_state::expression::ExpressionHandle,
        requirement: bool,
    ) -> Checked<bool> {
        use crate::read::types::TypeTruth;
        use crate::source_state::expression::{BinaryOperator, ExpressionNode};
        let table = &self.typed.expression_table;
        if expression.is_valid()
            && matches!(table.expression(expression), ExpressionNode::Boolean(true))
        {
            return Ok(true);
        }
        let mut conjuncts = vec![expression];
        let mut stated = Vec::new();
        while let Some(conjunct) = conjuncts.pop() {
            if conjunct.is_valid()
                && let ExpressionNode::Binary(binary) = table.expression(conjunct)
                && binary.operator == BinaryOperator::And
                && self.clause_truth(conjunct).is_none()
            {
                conjuncts.push(binary.right);
                conjuncts.push(binary.left);
                continue;
            }
            stated.push(conjunct);
        }
        let mut nothing = true;
        for conjunct in stated {
            let text = || table.display_name(conjunct);
            let at = || crate::SourceOrigin::of(table.source_span(conjunct));
            match self.clause_truth(conjunct) {
                Some(TypeTruth::Known(true)) => {}
                Some(TypeTruth::Known(false)) if requirement && !self.premise_reading => {
                    return Err(crate::reject(
                        id,
                        at(),
                        format!(
                            "the type arguments of this application do not meet its \
                             requirement `{}`: an application outside what its declaration \
                             admits is rejected, whatever value it is given",
                            text()
                        ),
                    ));
                }
                Some(TypeTruth::Known(false)) => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("type equation that is false for this application"),
                    ));
                }
                Some(TypeTruth::Open) if requirement && !self.premise_reading => {
                    return Err(crate::reject(
                        id,
                        at(),
                        format!(
                            "the generic body does not establish the requirement `{}` for its \
                             type parameter: its own requirements do not state that integer \
                             carrier family",
                            text()
                        ),
                    ));
                }
                Some(TypeTruth::Open) if requirement => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("integer carrier premise that is not a conjunction"),
                    ));
                }
                Some(TypeTruth::Open) => {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract(crate::read::types::OPEN_CARRIER_FAMILY),
                    ));
                }
                None => nothing = false,
            }
        }
        Ok(nothing)
    }

    /// A slice formal carries its borrowed descriptor. A loan of a stored
    /// value uses the referent's carrier. The executable signature and calling
    /// ABI use this same choice when they read the formal's type. A slice in
    /// a domain (`@[u8] in Path`) is still a slice: the domain is displayed
    /// on the referent, and a reference's domains are its referent's
    /// (`source_byte_view`).
    pub(in crate::read) fn borrowed_formal_carrier(
        &self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        referee: TypeReferenceHandle,
    ) -> Checked<(TypeReferenceHandle, BorrowedReferent)> {
        if self
            .source_scope
            .slice_application(self.typed, reference)
            .map_err(|reason| refuse_at(machine, Unserved::Type(reason)))?
            .is_some()
        {
            Ok((reference, BorrowedReferent::Slice))
        } else {
            Ok((referee, BorrowedReferent::Value))
        }
    }

    pub(in crate::read) fn formal_value_type(
        &mut self,
        machine: MachineId,
        carrier: TypeReferenceHandle,
        referent: BorrowedReferent,
    ) -> Checked<ValueType> {
        // A byte view in a domain is served on a formal: the signature
        // states the domain's predicate of the formal's bytes as an entry
        // requirement (`signature_predicates`), so every call owes it of the
        // view it passes and the body may rely on it.
        if referent == BorrowedReferent::Slice
            && let Some(value) = self.view_type_with_formal_access(machine, carrier, true)?
        {
            return Ok(value);
        }
        self.value_type(machine, carrier)
    }

    /// A formal's type, whether it is `[erased]`, and the reference it is
    /// passed by. An erased formal is scalar: an erased record travels in
    /// Terminal Psi's proof-term lane (`erased_proof_formals`), which a later
    /// slice serves.
    ///
    /// A formal of type `@T` or `@mutable T` is read as its referent type `T`
    /// with the reference beside it (`Borrowed`), for a builtin scalar or a
    /// plain record `T`. Stage 01 marks `x: @mutable T` mutable for the
    /// reference's exclusivity; that is the reference's access, not a `mutable`
    /// binding. The outer reference lifetime is retained separately from
    /// the referent's regions. A `@write T` formal remains unsupported.
    ///
    /// A `mutable` formal that holds its own value is read like any other: the
    /// binding mode says only that the body may assign and store into its
    /// own copy (`mutable_formal`), so it changes nothing a caller sees.
    /// Two kinds stay refused by name: an `[erased]` one, which names a
    /// term and has no storage to assign, and one of a type parameter,
    /// whose replaced value no slice disposes of yet.
    pub(in crate::read) fn formal(
        &mut self,
        id: MachineId,
        formal: &StateParameter,
    ) -> Checked<(ValueType, bool, Option<crate::body::Borrowed>)> {
        if !formal.symbol.is_valid() {
            return Err(refuse_at(
                id,
                Unserved::Spelling("parameter without a symbol"),
            ));
        }
        if formal.is_const {
            return Err(refuse_at(id, Unserved::Parameter("const parameter")));
        }
        let reference = match formal.type_reference.is_valid().then(|| {
            self.typed
                .type_reference_table
                .type_reference(formal.type_reference)
        }) {
            Some(TypeReferenceNode::Reference {
                referee, access, ..
            }) => Some((*referee, *access)),
            _ => None,
        };
        let erased = match formal.relevance {
            language_core::BindingRelevance::Relevant => false,
            language_core::BindingRelevance::Erased => true,
        };
        let Some((referee, access)) = reference else {
            // A machine that runs carries such evidence as an erased witness
            // nothing reads; what the evidence is, the mathematical
            // signature checks (`families::evidence_witness`).
            if erased && !self.mathematical && self.names_indexed_data(formal.type_reference) {
                if let Some(&owner) = self.symbols.get(id) {
                    self.complete_index_operators(id, owner, formal.type_reference)?;
                }
                return Ok((crate::read::families::evidence_witness(), true, None));
            }
            let value_type = self.value_type(id, formal.type_reference)?;
            if formal.is_mutable {
                let unserved = |what| Err(refuse_at(id, Unserved::Parameter(what)));
                if erased {
                    return unserved("mutable erased parameter");
                }
                if matches!(value_type, ValueType::Rigid(_)) {
                    return unserved("mutable parameter of a type parameter");
                }
            }
            if erased && value_type.policy().is_some() {
                return Err(refuse_at(
                    id,
                    Unserved::Parameter("erased parameter of a policy-qualified type"),
                ));
            }
            // An erased value of data indexed by values is evidence that
            // the mathematical signature reads (`families`).
            let evidence = self.mathematical
                && (self.family_of(value_type).is_some()
                    || self
                        .symbols
                        .get(id)
                        .and_then(|symbol| self.typed.machine_by_symbol(*symbol))
                        .is_some_and(|machine| self.in_named_law(machine)));
            if erased && value_type.scalar().is_none() && !evidence {
                return Err(refuse_at(
                    id,
                    Unserved::Parameter("erased parameter of a data type"),
                ));
            }
            return Ok((value_type, erased, None));
        };
        let unserved = |what| Err(refuse_at(id, Unserved::Parameter(what)));
        if erased {
            return unserved("erased reference parameter");
        }
        let (carrier, referent) =
            self.borrowed_formal_carrier(id, formal.type_reference, referee)?;
        // Retain the outer loan itself, independently of nested views in
        // its referent. A returned reference cannot borrow only a pointer
        // word or substitute a referent's nested lifetime for this one.
        let ordinary_region = if referent == BorrowedReferent::Slice {
            None
        } else {
            let identity = self
                .typed
                .normalized_type_identity_text(formal.type_reference);
            Some(self.borrowed_view_region(
                id,
                formal.type_reference,
                self.lifetime_owner,
                &identity,
            )?)
        };
        // Stage 01 sets `is_mutable` for an exclusive reference; a shared
        // one marked mutable would be a `mutable` binding of the carrier.
        if access == language_core::ReferenceAccess::Shared && formal.is_mutable {
            return unserved("mutable binding of a shared reference");
        }
        let value_type = self.formal_value_type(id, carrier, referent)?;
        // Incoming data is already established, whether lent shared or
        // exclusively. Stores through an exclusive loan owe the same data
        // clauses as owned stores; the existing storage windows require
        // restoration at normal handback. No predicate is waived here.
        let home = match value_type {
            ValueType::Rigid(_) => None,
            // Its place would be declared with the identity of a primitive
            // type the lowered form has no row for.
            ValueType::Scalar(_, qualification) if !qualification.is_none() => {
                return unserved("reference to a qualified scalar");
            }
            ValueType::Record(_, _, _) => None,
            ValueType::Scalar(scalar, _) => Some(
                Some(self.typed.normalized_type_identity_text(match scalar {
                    semantic_vocabulary::ScalarType::Integer(integer)
                        if matches!(
                            integer.width(),
                            Some(semantic_vocabulary::IntegerWidth::Parameter(_))
                        ) =>
                    {
                        carrier
                    }
                    _ => self.plain_scalar_reference(id, scalar)?,
                }))
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| {
                    refuse_at(id, Unserved::Spelling("referent type without an identity"))
                })?,
            ),
        };
        let outer = match ordinary_region {
            Some(region) => region,
            None => *self
                .region_tuple(value_type.regions())
                .first()
                .ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Parameter("view without its outer loan region"),
                    )
                })?,
        };
        let regions = self.intern_regions(vec![outer]);
        Ok((
            value_type,
            false,
            Some(crate::body::Borrowed {
                position: 0,
                access,
                referent,
                regions,
                home,
            }),
        ))
    }

    /// Machine `id`'s body, read with the machine as the owner of the
    /// lifetimes its types name (lifetimes.md: a named data application
    /// must "use binders declared in the lexical owner").
    pub fn body(&mut self, id: MachineId) -> Checked<Body> {
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::StorageDescription {
            return Err(refuse_at(
                id,
                Unserved::Declaration("body admission after storage metadata"),
            ));
        }
        let symbol = *terminal_check_tables::row(&self.symbols, id, id, Construct::Machine)?;
        let owner = std::mem::replace(&mut self.lifetime_owner, symbol);
        // Block slots belong to one body's statement at a time.
        let blocks = (
            std::mem::take(&mut self.block_slots),
            std::mem::take(&mut self.block_slot_base),
            self.block_floor.take(),
        );
        let read = self.read_body(id, symbol);
        (self.block_slots, self.block_slot_base, self.block_floor) = blocks;
        self.lifetime_owner = owner;
        read.map_err(|refusal| self.read_failure_at(refusal, symbol, "the body"))
    }

    // The outer caller may only receive a refusal, without the partial machine
    // roster. Keep the actual declaration here, where its identity is known:
    // its name, and its position when the refused construct has none of its
    // own, so the diagnostic leads to the file, line and column even inside
    // a dependency. The innermost declaration read places the refusal; an
    // outer one only adds its name.
    pub(in crate::read) fn read_failure_at(
        &self,
        mut refusal: terminal_check_tables::Refusal,
        declaration: SymbolHandle,
        part: &str,
    ) -> terminal_check_tables::Refusal {
        refusal.detail.push_str(&format!(
            " while reading {part} of `{}`",
            self.typed.symbols.display_path(declaration, "::")
        ));
        if refusal.source_span.is_none() {
            refusal.source_span = self
                .typed
                .symbols
                .symbol_provenance_source_span(declaration)
                .filter(|span| *span != source_text::SourceSpan::default());
        }
        refusal
    }

    fn read_body(&mut self, id: MachineId, symbol: SymbolHandle) -> Checked<Body> {
        let typed = self.typed;
        let signature =
            terminal_check_tables::row(&self.signatures, id, id, Construct::Machine)?.clone();
        // A requirement has no statement to read: its formals and nothing.
        if self.requirements.contains(&id) {
            return Ok(Body {
                assembly_target_requirement: Default::default(),
                slots: signature.parameters,
                statements: Vec::new(),
            });
        }
        let (machine, state) = self.declaration(id, symbol)?;
        // A theorem over indexed data is an induction over its evidence,
        // read from its own body and not lowered (`families`).
        if self.mathematical && self.is_family_theorem(machine) {
            let theorem = self.family_theorem(id, machine, state)?;
            self.family_theorems.push((id, theorem));
            return Ok(Body {
                assembly_target_requirement: Default::default(),
                slots: signature.parameters,
                statements: Vec::new(),
            });
        }
        // A machine that runs cites such a theorem by calling it. The
        // call does nothing: the theorem is its formals and its contract,
        // and the mathematical signature judges what it guarantees
        // (`families`), so there is no body to read here.
        if self.is_family_theorem(machine) {
            return Ok(Body {
                assembly_target_requirement: Default::default(),
                slots: signature.parameters,
                statements: Vec::new(),
            });
        }
        // An operation on a quotient given by an operation on its
        // representatives has nothing to lower: the signature judges the
        // theorems it selects (`quotients`).
        if self.mathematical
            && let Some(lifted) = self.lifted_operation(id, state)?
        {
            self.lifted_operations.push((id, lifted));
            return Ok(Body {
                assembly_target_requirement: Default::default(),
                slots: signature.parameters,
                statements: Vec::new(),
            });
        }
        let row = self.machine_rows.get(id).ok_or_else(|| missing_row(id))?;
        self.scope.clone_from(&row.context.scope);
        self.source_scope.clone_from(&row.context.source_scope);
        self.const_scope.clone_from(&row.context.const_scope);
        self.rigid_carriers.clone_from(&row.context.rigid_carriers);
        let synthetic_width_binders = row.context.synthetic_width_binders;
        self.lifetime_owner = symbol;
        let formals = span(
            |span| typed.state_parameters.span(span),
            state.parameters,
            id,
            "parameter span",
        )?;
        // A generic check form's value parameters are the formals after the
        // authored ones, as its signature was read.
        let mut binders = if row.context.value_parameters == 0 {
            Vec::new()
        } else {
            self.value_binders(id, machine)?
        };
        if synthetic_width_binders > 0 {
            let width_scalar = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::width_binder(),
            );
            for index in 0..synthetic_width_binders {
                binders.push(ValueBinder {
                    symbol: SymbolHandle::invalid(),
                    name: format!("__carrier_width_{index}"),
                    value_type: ValueType::plain(width_scalar),
                });
            }
        }
        if formals.len() + binders.len() != signature.parameters.len() {
            return Err(refuse_at(
                id,
                Unserved::Machine("formals that differ from the signature's"),
            ));
        }
        let mut slot_names: Vec<String> = formals
            .iter()
            .map(|formal| formal.name.as_str().to_owned())
            .chain(binders.iter().map(|binder| binder.name.clone()))
            .collect();
        let mut slots: Vec<Slot> = formals
            .iter()
            .map(|formal| (formal.symbol, formal.is_mutable))
            .chain(binders.iter().map(|binder| (binder.symbol, false)))
            .zip(&signature.parameters)
            .enumerate()
            .map(|(position, ((symbol, is_mutable), value_type))| {
                // A borrowed formal names the caller's storage: a scalar
                // referent is read and stored in place like a home, a record
                // referent like a record formal's root; `@mutable` lets the body
                // store into it, `&` does not.
                //
                // A `mutable` formal that holds its own value is the callee's
                // own storage, initialised from the argument, and is
                // assigned and stored into as a `mutable` local is: a scalar is
                // rebound to the assigned value, so the formal's entry
                // value keeps its identity and every entry fact stays a
                // fact about that value only (fact_validity.md: "Current
                // body values are not entry snapshots"); a record is stored
                // into by field in its own parameter place, which holds the
                // copy the call passed.
                let borrowed = signature
                    .borrowed(position)
                    .map(|reference| reference.access);
                Slot {
                    symbol,
                    value_type: *value_type,
                    assignable: match borrowed {
                        Some(access) => access.is_exclusive(),
                        None => is_mutable,
                    },
                    homed: borrowed.is_some() && value_type.scalar().is_some(),
                    // Case analysis in the kernel demands a term but never a runtime value.
                    erased: signature.is_erased(position)
                        && !(self.mathematical && self.in_named_law(machine)),
                    borrowed,
                    borrowed_regions: signature
                        .borrowed(position)
                        .map_or(crate::body::Regions::NONE, |reference| reference.regions),
                }
            })
            .collect();
        let ranking = self.ranking(id, machine, &slots)?;
        self.signatures
            .get_mut(id)
            .ok_or_else(|| refuse_at(id, Unserved::Machine("missing signature")))?
            .ranking = ranking;
        let statements = typed.statement_table.statements(state.statement_nodes);
        if let Some(names) = self.machine_names_mut(id) {
            for (position, statement) in statements.iter().enumerate() {
                if let StatementNode::Transition(transition) = statement {
                    names.exits.push((transition.source_span, position));
                }
            }
            names.fall_off = match statements.last() {
                Some(StatementNode::Expression(_)) => statements.len() - 1,
                _ => statements.len(),
            };
        }
        let mut body = Vec::with_capacity(statements.len());
        let mut completed = false;
        // Set once an arm whose guard closed type equations decide as true
        // has completed the machine: the arms after it are the branches of
        // other types, which no value of this application reaches. They are
        // left unread, because they are typed under an equation that is
        // false here (`threshold<u32>` still holds the arm that returns a
        // `u64`).
        let mut statically_completed = false;
        self.static_truths.clear();
        let mut position = 0;
        while let Some(statement) = statements.get(position) {
            let handle = state
                .statement_nodes
                .handle_at(u32::try_from(position).map_err(|_| {
                    refuse_at(
                        id,
                        Unserved::Statement("statement position exceeds its source arena"),
                    )
                })?);
            if statically_completed && let StatementNode::Transition(transition) = statement {
                // A later closed type predicate still has checked operators.
                // This specialization reads neither a runtime guard nor its target.
                let read = match transition.guard {
                    crate::source_state::statement::TransitionGuardNode::When(guard)
                        if matches!(
                            self.read_static_truth(
                                id,
                                symbol,
                                guard,
                                crate::read::types::Reading::Value
                            )?,
                            Some(crate::read::types::TypeTruth::Known(_))
                        ) =>
                    {
                        TransitionRead::Guard
                    }
                    _ => TransitionRead::None,
                };
                self.completed_operators
                    .record_transition(machine.symbol, handle, read);
                position += 1;
                continue;
            }
            if completed {
                return Err(refuse_at(
                    id,
                    Unserved::Completion("statement after an unconditional arm"),
                ));
            }
            let last = position + 1 == statements.len();
            // A statement skipped by `continue` may still have read a block.
            self.join_block_slots(&mut slots, &mut slot_names);
            self.block_slot_base = slots.len();
            let read = match statement {
                StatementNode::Assembly(
                    crate::source_state::statement::AssemblyControlPoint::Entry(graph),
                ) => {
                    let graph = typed.statement_table.assembly(*graph);
                    let end = position + 1 + graph.statement_count as usize;
                    let local = statements.get(position + 1..end).ok_or_else(|| {
                        refuse_at(
                            id,
                            Unserved::Statement("assembly outside the containing statement body"),
                        )
                    })?;
                    let (assembly, returns) = self.assembly_machine(
                        id,
                        state.symbol,
                        &slots,
                        graph,
                        local,
                        signature.result,
                    )?;
                    body.extend(assembly);
                    completed = returns;
                    position = end;
                    continue;
                }
                StatementNode::Assembly(_) => {
                    return Err(refuse_at(id, Unserved::Statement("assembly")));
                }
                StatementNode::AssemblyFact(_) => {
                    return Err(refuse_at(id, Unserved::Statement("assembly fact")));
                }
                StatementNode::Assignment(assignment) => self.assignment(id, &slots, assignment)?,
                StatementNode::Call(call) => {
                    if let Some((statement, _)) = self.assembly_call_statement(id, &slots, call)? {
                        statement
                    } else {
                        let called = self.call_statement_at(
                            id,
                            &slots,
                            state
                                .statement_nodes
                                .handle_at(u32::try_from(position).map_err(|_| {
                                    refuse_at(
                                        id,
                                        Unserved::Statement("statement coordinate overflows"),
                                    )
                                })?),
                        )?;
                        Statement::Evaluate {
                            expression: called,
                            discards_result: call.discards_result,
                        }
                    }
                }
                StatementNode::Evaluate {
                    expression,
                    discards_result,
                } => self.evaluated_expression(id, &slots, *expression, *discards_result)?,
                StatementNode::Expression(expression) => {
                    let expected = if last { signature.result } else { None };
                    let mut expression = self.expression(id, &slots, *expression, expected)?;
                    // The expression is the whole statement, or the machine's
                    // terminal expression: both are suspension positions.
                    crate::lower::operational::boundary(&mut expression);
                    match (last, signature.result) {
                        (true, Some(result)) => {
                            if !expression.diverges()
                                && !self.agrees(expression.result, Some(result))
                            {
                                return Err(self.mistyped(
                                    id,
                                    expression.source,
                                    crate::read::rejections::Destination::Result,
                                    Some(result),
                                    expression.result,
                                    "final value type",
                                ));
                            }
                            completed = true;
                            if let (Some(names), Some(span)) =
                                (self.machine_names_mut(id), expression.source.span())
                            {
                                names.exits.push((span, position));
                            }
                            Statement::Arm {
                                guard: ArmGuard::Always,
                                source: expression.source,
                                target: Target::Value(expression),
                            }
                        }
                        (false, _) | (true, None) => Statement::Evaluate {
                            expression,
                            discards_result: false,
                        },
                    }
                }
                StatementNode::LocalData(local)
                    if local.role == language_core::LocalBindingRole::RecordPattern =>
                {
                    // A nominal owned pattern ends its wrapper before the
                    // following field bindings. Other markers bind nothing.
                    let decomposition = self.record_pattern(id, &slots, local)?;
                    if let Some(statement) = decomposition {
                        // The common tail advances this real event. The next
                        // statement is the first component binding, not part
                        // of the marker, and must still enter the slot scope.
                        statement
                    } else {
                        position += 1;
                        continue;
                    }
                }
                StatementNode::LocalData(local)
                    if local.role == language_core::LocalBindingRole::AtomicObservedResult =>
                {
                    let (slot, statement) =
                        self.atomic_binding(id, &slots, local, statements.get(position + 1))?;
                    self.join_block_slots(&mut slots, &mut slot_names);
                    slots.push(slot);
                    slot_names.push(local.name.as_str().to_owned());
                    position += 1;
                    statement
                }
                StatementNode::LocalData(local) => {
                    let (slot, statement) = self.local(id, &slots, local).map_err(|refusal| {
                        self.read_failure_at(refusal, local.symbol, "the local binding")
                    })?;
                    if !local.is_mutable
                        && let Some(truth) = self.static_truth(local.initial_value)
                    {
                        self.static_truths.push((local.symbol, truth));
                    }
                    self.join_block_slots(&mut slots, &mut slot_names);
                    slots.push(slot);
                    slot_names.push(local.name.as_str().to_owned());
                    statement
                }
                // A case arm starts a dispatch over a sum, which takes the
                // whole run of arms and completes the machine.
                StatementNode::Transition(transition) if self.case_arm(transition) => {
                    let (dispatch, taken) = self.dispatch(
                        id,
                        &slots,
                        state.statement_nodes.handles().skip(position),
                        signature.result,
                    )?;
                    for arm in state.statement_nodes.handles().skip(position).take(taken) {
                        self.completed_operators.record_transition(
                            machine.symbol,
                            arm,
                            TransitionRead::GuardAndTarget,
                        );
                    }
                    completed = true;
                    position += taken.saturating_sub(1);
                    dispatch
                }
                StatementNode::Transition(transition) => {
                    // An arm whose guard closed type equations decide: a
                    // false one is the branch of another type and is left
                    // unread; a true one is taken unconditionally.
                    let decided = match transition.guard {
                        crate::source_state::statement::TransitionGuardNode::When(guard) => {
                            self.static_truth(guard)
                        }
                        crate::source_state::statement::TransitionGuardNode::Always => None,
                    };
                    self.completed_operators.record_transition(
                        machine.symbol,
                        handle,
                        if decided == Some(false) {
                            TransitionRead::Guard
                        } else {
                            TransitionRead::GuardAndTarget
                        },
                    );
                    if decided == Some(false) {
                        self.transition_predicate(id, &slots, transition)?;
                        position += 1;
                        continue;
                    }
                    let (guard, target) = self.transition(id, &slots, handle, signature.result)?;
                    let guard = match (decided, guard) {
                        (Some(true), _) => {
                            statically_completed = true;
                            ArmGuard::Always
                        }
                        (_, None) => ArmGuard::Always,
                        (_, Some(condition)) if transition.ends_dispatch => {
                            ArmGuard::Final(condition)
                        }
                        (_, Some(condition)) => ArmGuard::When(condition),
                    };
                    completed = guard.closes_dispatch();
                    Statement::Arm {
                        guard,
                        target,
                        source: SourceOrigin::of(transition.source_span),
                    }
                }
            };
            self.join_block_slots(&mut slots, &mut slot_names);
            body.push(read);
            position += 1;
        }
        self.join_block_slots(&mut slots, &mut slot_names);
        if let Some(names) = self.machine_names_mut(id) {
            for statement in &body {
                bindings(statement, &slot_names, &mut names.bindings);
                value_exits(statement, &mut names.exits);
            }
        }
        self.admitted_bodies.include(machine.symbol);
        Ok(Body {
            assembly_target_requirement: machine.assembly_target_requirement,
            slots: slots.iter().map(|slot| slot.value_type).collect(),
            statements: body,
        })
    }
}

impl Program<'_> {
    /// The block locals the statement just read bound take their numbered
    /// slots after the body's, before the statement's own binding.
    fn join_block_slots(&mut self, slots: &mut Vec<Slot>, slot_names: &mut Vec<String>) {
        for (slot, name) in self.block_slots.drain(..) {
            slots.push(slot);
            slot_names.push(name);
        }
    }
}

/// Whether a formal is a `mutable` binding of its own value. Stage 01 also marks
/// `x: @mutable T` mutable, for the reference's exclusivity; that formal names
/// the caller's storage and is not a binding the body may replace.
fn mutable_formal(
    formal: &StateParameter,
    borrowed: Option<language_core::ReferenceAccess>,
) -> bool {
    formal.is_mutable && borrowed.is_none()
}

/// Every span of a value expression whose result a binder receives, with
/// that binder (`MachineNames::bindings`): a whole-value binding receives
/// its expression into the slot's name, and an arm's value is the return
/// value. A guard, a store and an expression evaluated for effect have no
/// binder.
fn bindings(statement: &Statement, slot_names: &[String], out: &mut Vec<(SourceSpan, Binder)>) {
    match statement {
        Statement::Observe { slot, value } | Statement::Bind { slot, value } => {
            if let Some(name) = slot_names.get(*slot) {
                spans(value, &Binder::Local(name.clone()), out);
            }
        }
        Statement::Arm { target, .. } => target_spans(target, out),
        Statement::Dispatch { arms, default, .. } => {
            for (_, target, _) in arms {
                target_spans(target, out);
            }
            if let Some((target, _)) = default {
                target_spans(target, out);
            }
        }
        Statement::AssemblyRegister { .. }
        | Statement::AssemblyAdjacent { .. }
        | Statement::AssemblyGraph { .. }
        | Statement::RegisterAccess { .. }
        | Statement::GlobalDescriptorTable { .. }
        | Statement::CaptureReference { .. }
        | Statement::Decompose { .. }
        | Statement::Declare { .. }
        | Statement::Witness { .. }
        | Statement::Store { .. }
        | Statement::Evaluate { .. } => {}
    }
}

/// A value exit completes at its value expression's span rather than its
/// arm's, so each one takes the statement position of the arm it ends
/// (`MachineNames::exits`).
fn value_exits(statement: &Statement, exits: &mut Vec<(SourceSpan, usize)>) {
    let arms: Vec<(&Target, SourceOrigin)> = match statement {
        Statement::Arm { target, source, .. } => vec![(target, *source)],
        Statement::Dispatch { arms, default, .. } => arms
            .iter()
            .map(|(_, target, source)| (target, *source))
            .chain(default.iter().map(|(target, source)| (target, *source)))
            .collect(),
        Statement::AssemblyRegister { .. }
        | Statement::AssemblyAdjacent { .. }
        | Statement::AssemblyGraph { .. }
        | Statement::RegisterAccess { .. }
        | Statement::GlobalDescriptorTable { .. }
        | Statement::CaptureReference { .. }
        | Statement::Decompose { .. }
        | Statement::Declare { .. }
        | Statement::Witness { .. }
        | Statement::Observe { .. }
        | Statement::Bind { .. }
        | Statement::Store { .. }
        | Statement::Evaluate { .. } => Vec::new(),
    };
    for (target, arm) in arms {
        let (Target::Value(value) | Target::AssemblyReturn(_, value), Some(arm)) =
            (target, arm.span())
        else {
            continue;
        };
        let Some(span) = value.source.span() else {
            continue;
        };
        let position = exits
            .iter()
            .find(|(exit, _)| *exit == arm)
            .map(|(_, position)| *position);
        if let Some(position) = position {
            exits.push((span, position));
        }
    }
}

fn target_spans(target: &Target, out: &mut Vec<(SourceSpan, Binder)>) {
    if let Target::Value(value) | Target::AssemblyReturn(_, value) = target {
        spans(value, &Binder::ReturnValue, out);
    }
}

fn spans(expression: &Expression, binder: &Binder, out: &mut Vec<(SourceSpan, Binder)>) {
    if let Some(span) = expression.source.span() {
        out.push((span, binder.clone()));
    }
    match &expression.kind {
        ExpressionKind::TheoremApplication { arguments, .. }
        | ExpressionKind::Applied { arguments, .. } => {
            for argument in arguments {
                spans(argument, binder, out);
            }
        }
        ExpressionKind::Atomic(operation) => {
            for operand in operation.inputs() {
                spans(operand, binder, out);
            }
        }
        ExpressionKind::RegisterAccess { inputs, .. } => {
            for input in inputs {
                spans(input, binder, out);
            }
        }
        ExpressionKind::DescriptorControl(operation) => {
            for (input, _) in operation.inputs() {
                spans(input, binder, out);
            }
        }
        ExpressionKind::SavedSubject(_)
        | ExpressionKind::Integer(_)
        | ExpressionKind::WideInteger(_)
        | ExpressionKind::Float(_)
        | ExpressionKind::ErasedApplication(_)
        | ExpressionKind::ScalarApplication { .. }
        | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::MachineValue { .. }
        | ExpressionKind::Zero
        | ExpressionKind::Boolean(_)
        | ExpressionKind::Slot(_) => {}
        ExpressionKind::PackedInteger {
            operands: elements, ..
        }
        | ExpressionKind::Array { elements } => {
            for element in elements {
                spans(element, binder, out);
            }
        }
        ExpressionKind::CollectionSubslice { base, start, end } => {
            for operand in std::iter::once(base.as_ref())
                .chain(start.as_deref())
                .chain(end.as_deref())
            {
                spans(operand, binder, out);
            }
        }
        ExpressionKind::Index { base, index } | ExpressionKind::ByteElement { base, index, .. } => {
            spans(base, binder, out);
            spans(index, binder, out);
        }
        ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
            for (_, field) in fields {
                spans(field, binder, out);
            }
        }
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::CollectionView { base, .. }
        | ExpressionKind::CollectionFixedArray { base, .. }
        | ExpressionKind::StorageLocation { place: base, .. }
        | ExpressionKind::CollectionMeasure { base, .. }
        | ExpressionKind::ByteSequencePredicate { base, .. } => {
            spans(base, binder, out);
        }
        ExpressionKind::IsCase { subject, .. } => spans(subject, binder, out),
        ExpressionKind::Block { value, .. } => {
            if let Some(value) = value {
                spans(value, binder, out);
            }
        }
        ExpressionKind::Borrow { place, .. }
        | ExpressionKind::EstablishAccessReference { place, .. } => spans(place, binder, out),
        ExpressionKind::Match {
            subjects,
            arms,
            default,
            ..
        } => {
            for subject in subjects {
                spans(&subject.value, binder, out);
            }
            for (_, arm) in arms {
                spans(arm, binder, out);
            }
            if let Some(default) = default {
                spans(default, binder, out);
            }
        }
        ExpressionKind::TestMembership {
            subject: left,
            predicate: right,
            ..
        }
        | ExpressionKind::Strict { left, right, .. }
        | ExpressionKind::ShortCircuit { left, right, .. } => {
            spans(left, binder, out);
            spans(right, binder, out);
        }
        ExpressionKind::OwnedTemporary { value: operand, .. }
        | ExpressionKind::Not(operand)
        | ExpressionKind::BitwiseNot(operand)
        | ExpressionKind::Cast(operand)
        | ExpressionKind::Requalify(operand)
        | ExpressionKind::NativeBorrow { operand, .. }
        | ExpressionKind::Referent(operand)
        | ExpressionKind::Establish { operand, .. }
        | ExpressionKind::RequireValueIndices { operand, .. } => {
            spans(operand, binder, out);
        }
        ExpressionKind::Call {
            callee, arguments, ..
        } => {
            if let Some(operand) = callee.operand() {
                spans(operand, binder, out);
            }
            for argument in arguments {
                spans(argument, binder, out);
            }
        }
    }
}

/// Whose clauses a contract read is reading, for what an absent `crashes` row
/// means: on a machine, inference when private and no route when public; on
/// a requirement, deferral to the selected member. An authored `crashes
/// none` leaves no row on either, so it is carried beside them.
#[derive(Clone, Copy)]
pub(in crate::read) enum Declarer {
    Machine {
        declares_no_crash_route: bool,
        is_public: bool,
    },
    Requirement {
        declares_no_crash_route: bool,
    },
    RuntimeCallable {
        declares_no_crash_route: bool,
    },
    Boundary {
        declares_no_crash_route: bool,
    },
    Schema {
        declares_no_crash_route: bool,
        is_boundary: bool,
    },
}

struct PreparedFormalValues {
    shapes: Vec<crate::body::FormalValueShape>,
    result: bool,
    values: Vec<Option<ValueId>>,
}

impl PreparedFormalValues {
    fn matches(&self, signature: &Signature) -> bool {
        self.shapes.len() == signature.parameters.len()
            && self
                .shapes
                .iter()
                .zip(&signature.parameters)
                .enumerate()
                .all(|(position, (shape, value_type))| {
                    shape.declared == value_type.declared().is_some()
                        && shape.erased == signature.is_erased(position)
                        && shape.borrowed == signature.borrowed(position).is_some()
                })
            && self.result == signature.result.and_then(ValueType::declared).is_some()
            && self.values == signature.formal_values()
    }
}

/// One value parameter of a generic check form: the binder's symbol, which
/// is what a name in the body or a clause resolves to, its spelling for
/// diagnostics, and its carrier.
pub(in crate::read) struct ValueBinder {
    pub(in crate::read) symbol: SymbolHandle,
    pub(in crate::read) name: String,
    pub(in crate::read) value_type: ValueType,
}

/// One machine's rows in every machine table, from its read signature
/// (`Program::complete_row`).
pub(in crate::read) struct MachineRow {
    pub(in crate::read) signature: crate::body::Signature,
    pub(in crate::read) context: MachineContext,
}

#[derive(Default)]
pub(crate) struct MachineContext {
    pub(crate) names: MachineNames,
    pub(crate) value_parameters: usize,
    pub(crate) value_arguments: Vec<semantic_vocabulary::ScalarTerm>,
    pub(in crate::read) scope: Vec<(SymbolHandle, ValueType)>,
    pub(in crate::read) source_scope: std::sync::Arc<crate::source_state::SourceTypeScope>,
    pub(in crate::read) const_scope: Vec<crate::read::ConstBinding>,
    pub(in crate::read) rigid_carriers: Vec<(
        terminal_check_tables::values::RigidType,
        crate::read::carriers::CarrierFacts,
    )>,
    pub(in crate::read) synthetic_width_binders: usize,
}

#[derive(Default)]
pub(in crate::read) struct ReservedMachineRow {
    complete: bool,
    context: MachineContext,
}

/// One type parameter's binding in a `Reading::Alternative` check form.
#[derive(Clone, Copy)]
enum AlternativeValue {
    Value(ValueType),
    CarrierFamily(crate::read::carriers::CarrierFamily),
}

/// How a machine's declaration is read.
enum Reading {
    /// No generic parameter: every machine of a concrete module.
    Closed,
    /// Only the root implementation body of a conformance witness, under
    /// its own authored contract. Its callees still use `Closed` routes.
    Implementation,
    /// A body rooted by its exact supplied requirement. It has the same
    /// advertised runtime contract; boundary bodies remain uncallable by name.
    Provider,
    /// The entry of a generic check form, its parameters rigid.
    GenericEntry,
    /// A generic machine at the type arguments of one call in a generic
    /// check form's entry, in declaration order.
    Applied(Vec<ValueType>),
    /// The entry of one alternative's check of a finite or carrier-family type
    /// partition: the generic machine with its body, each type parameter fixed
    /// to that alternative's type or carrier family (`elaborate_alternatives`).
    Alternative(Vec<AlternativeValue>),
}

/// Build the opaque per-invocation callback result-relation statement
/// `F::ensures(a_0, ..., a_{n-1}, result) == true` over an abstract callback
/// requirement's formals and result (immutable arguments first scope).
fn callback_result_relation_statement(
    id: MachineId,
    parameter: SymbolHandle,
    signature: &Signature,
) -> Checked<
    Option<(
        semantic_vocabulary::ClauseDeclaration,
        semantic_vocabulary::Proposition,
    )>,
> {
    use semantic_vocabulary::{
        ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, Proposition, ScalarTerm,
        ScalarType, ValueId,
    };
    if !signature.erased.is_empty() || signature.borrowed.iter().any(|b| b.access.is_exclusive()) {
        return Ok(None);
    }
    let unavailable = |what| refuse_at(id, Unserved::Contract(what));
    let mut values = Vec::new();
    let mut scalar_count = 0u64;
    let mut place_count = 0u64;
    for (position, &ty) in signature.parameters.iter().enumerate() {
        let is_borrowed = signature.borrowed(position).is_some();
        let (carrier, operand) = match ty {
            ValueType::Scalar(scalar_type, _) if !is_borrowed => {
                scalar_count += 1;
                let value =
                    ValueId::new(scalar_count).ok_or_else(|| unavailable("formal identity"))?;
                (
                    ClauseCarrier::Scalar(scalar_type),
                    ClauseOperand::Scalar(ScalarTerm::value(value, scalar_type)),
                )
            }
            ValueType::Record(record, ..) => {
                place_count += 1;
                let place = semantic_vocabulary::PlaceId::new(place_count)
                    .ok_or_else(|| unavailable("formal place identity"))?;
                (
                    ClauseCarrier::Structural(record),
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        place,
                        Vec::new(),
                    )),
                )
            }
            _ => return Ok(None),
        };
        values.push(ClauseValue { carrier, operand });
    }
    if let Some(result) = signature.result {
        let (carrier, operand) = match result {
            ValueType::Scalar(scalar_type, _) => {
                let value =
                    ValueId::new(scalar_count + 1).ok_or_else(|| unavailable("result identity"))?;
                (
                    ClauseCarrier::Scalar(scalar_type),
                    ClauseOperand::Scalar(ScalarTerm::value(value, scalar_type)),
                )
            }
            ValueType::Record(record, ..) => {
                let place = semantic_vocabulary::PlaceId::new(place_count + 1)
                    .ok_or_else(|| unavailable("result place identity"))?;
                (
                    ClauseCarrier::Structural(record),
                    ClauseOperand::Input(semantic_vocabulary::StructuralCaseSubject::new(
                        place,
                        Vec::new(),
                    )),
                )
            }
            ValueType::Rigid(_) => return Ok(None),
        };
        values.push(ClauseValue { carrier, operand });
    }
    let declaration = Program::callback_result_relation_declaration(parameter);
    let arg_count =
        u32::try_from(values.len()).map_err(|_| unavailable("clause term table overflow"))?;
    values.push(ClauseValue {
        carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
        operand: ClauseOperand::Application {
            declaration,
            arguments: (0..arg_count).collect(),
        },
    });
    values.push(ClauseValue {
        carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
        operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
    });
    Ok(Some((
        declaration,
        Proposition::DeclarationIdentity(ClauseIdentity {
            values,
            left: arg_count,
            right: arg_count + 1,
        }),
    )))
}
