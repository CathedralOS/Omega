#![deny(clippy::wildcard_enum_match_arm)]

use super::*;
use crate::publication::identity as foreign;

impl<'t> Program<'t> {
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
        let mut row = None;
        for candidate in self.typed.deferred_refusals_of(declaration) {
            if candidate.request
                == crate::source_state::deferred_refusals::DeferredRequest::LayoutPolicyStorage
            {
                continue;
            }
            if self.alternative.is_some()
                && candidate.request
                    == crate::source_state::deferred_refusals::DeferredRequest::UnresolvedCallTarget
            {
                continue;
            }
            if candidate.request.is_violation() {
                row = Some(candidate);
                break;
            }
            if row.is_none() {
                row = Some(candidate);
            }
        }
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
            return Err(foreign(id, "callee without a symbol"));
        }
        let machine = typed
            .machine_by_symbol(symbol)
            .ok_or_else(|| foreign(id, "call target is not a machine declaration"))?;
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
            return Err(if states.is_empty() {
                foreign(id, "machine has no states")
            } else {
                crate::reject(
                    id,
                    self.declared_at(machine.symbol),
                    "static machine must have exactly one state",
                )
            });
        };
        Ok((machine, state))
    }

    pub(super) fn machine_shape(
        &self,
        id: MachineId,
        machine: &Machine,
        reading: &Reading,
    ) -> Checked<()> {
        let reading = if self.rigid && matches!(reading, Reading::Implementation) {
            &Reading::GenericEntry
        } else {
            reading
        };
        let unserved = |what| Err(refuse_at(id, Unserved::Machine(what)));
        if self
            .typed
            .executable_application_template(machine.symbol)
            .map_err(|what| foreign(id, what))?
            .is_some()
        {
            for state in self.typed.machine_states(machine) {
                self.typed
                    .executable_callable_template(state.symbol)
                    .map_err(|what| foreign(id, what))?
                    .ok_or_else(|| foreign(id, "generated entry has no retained application"))?;
            }
        }
        // The entry of a generic check form keeps its parameters, each
        // rigid; a generic machine it calls is read at the call's type
        // arguments; every other machine is closed.
        let generic_entry = matches!(reading, Reading::GenericEntry);
        if machine.lexical_region_origin.is_some() {
            return Err(foreign(
                id,
                "machine carries an unexpected lexical region origin",
            ));
        }
        // A token spelling associates this ordinary declaration with a source
        // operator occurrence. Typing prepares its unique closed selection as
        // a call, retaining the authored choice and ordered operands. The
        // spelling contributes no receiver or checking evidence: read this
        // complete machine's signature, contracts and body by the same path.
        // An admission claim has no body: the mathematical signature states
        // its `ensures` as an assumed law (contracts.md, "Axioms and
        // receiving policy"), and its signature is read as any law's is.
        let claim = self.mathematical && self.is_admission_claim(machine.symbol);
        if machine.supply_mode != source_declarations::MachineSupplyMode::CheckedBody && !claim {
            return unserved("supply mode other than a checked body");
        }
        if machine.purpose == MachinePurpose::ProviderDefaults {
            return Err(crate::reject(
                id,
                self.declared_at(machine.symbol),
                "provider_defaults declaration cannot be invoked as a machine",
            ));
        }
        if !claim
            && (!machine.body_is_present || machine.body_status != MachineBodyStatus::Complete)
        {
            return Err(crate::reject(
                id,
                self.declared_at(machine.symbol),
                "machine has no complete body",
            ));
        }
        if machine.structural_type_equations_pending {
            return Err(foreign(
                id,
                "machine retains pending structural type equations",
            ));
        }
        if (machine.service_reach_is_installation_bound
            || self
                .typed
                .service_reach_rows
                .is_abstract(machine.service_reach_row))
            && self.conformer_requirement(id, machine)?.is_none()
        {
            return Err(crate::reject(
                id,
                self.declared_at(machine.symbol),
                "service reach bound by an installation requires a boundary requirement",
            ));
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
        if own_parameters.is_empty() != machine.type_parameters.is_empty() {
            return Err(foreign(id, "type parameter span"));
        }
        // Each refusal says which rule the parameters broke and names the
        // declaration: they are different constructs with different work
        // behind them, and one shared text sent a reader to the wrong one.
        let unserved_parameters = |what| Err(refuse_parameters(id, what, machine.name.as_str()));
        // A logical parameter selects no executable specialization. Retain its
        // erased formal when reading the body; callers still supply its proof.
        match reading {
            Reading::Closed | Reading::Implementation | Reading::Provider => {
                if !own_parameters.iter().all(|parameter| {
                    matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Proof { .. }
                    )
                }) {
                    return unserved_parameters("generic machine read without arguments");
                }
            }
            // The storage checker carries each parameter's declared bound
            // and unknown contents through ordinary transfers and borrows.
            Reading::GenericEntry => {
                let parameters = self.generic_parameters(id, machine)?;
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
                        crate::source_state::data::TypeParameterKind::Machine {
                            contract:
                                crate::source_state::data::MachineParameterContract::RequirementIdentity,
                        }
                        | crate::source_state::data::TypeParameterKind::Proposition { .. } => {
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
                let parameters = self.generic_parameters(id, machine)?;
                let mut type_count = 0usize;
                let mut unsupported_kind = false;
                for parameter in parameters {
                    match parameter.kind {
                        crate::source_state::data::TypeParameterKind::Type => {
                            type_count += 1;
                        }
                        crate::source_state::data::TypeParameterKind::Const { .. }
                        | crate::source_state::data::TypeParameterKind::Proof { .. }
                        | crate::source_state::data::TypeParameterKind::Value { .. }
                        | crate::source_state::data::TypeParameterKind::Machine {
                            contract:
                                crate::source_state::data::MachineParameterContract::Structural(_)
                                | crate::source_state::data::MachineParameterContract::Nominal { .. },
                        } => {}
                        crate::source_state::data::TypeParameterKind::Implementation
                        | crate::source_state::data::TypeParameterKind::Machine {
                            contract:
                                crate::source_state::data::MachineParameterContract::RequirementIdentity,
                        }
                        | crate::source_state::data::TypeParameterKind::Proposition { .. } => {
                            unsupported_kind = true;
                        }
                    }
                }
                if type_count != arguments.len() {
                    return Err(foreign(
                        id,
                        "generic machine application received wrong type argument count",
                    ));
                }
                if unsupported_kind {
                    return unserved_parameters(
                        "application differs from its complete type and const binder roster",
                    );
                }
            }
            Reading::Alternative(arguments) => {
                let mut type_count = 0usize;
                let mut unsupported_kind = false;
                for parameter in own_parameters.iter() {
                    match parameter.kind {
                        crate::source_state::data::TypeParameterKind::Type => {
                            type_count += 1;
                        }
                        crate::source_state::data::TypeParameterKind::Const { .. }
                        | crate::source_state::data::TypeParameterKind::Proof { .. }
                        | crate::source_state::data::TypeParameterKind::Value { .. }
                        | crate::source_state::data::TypeParameterKind::Machine {
                            contract:
                                crate::source_state::data::MachineParameterContract::Structural(_)
                                | crate::source_state::data::MachineParameterContract::Nominal { .. },
                        } => {}
                        crate::source_state::data::TypeParameterKind::Implementation
                        | crate::source_state::data::TypeParameterKind::Machine {
                            contract:
                                crate::source_state::data::MachineParameterContract::RequirementIdentity,
                        }
                        | crate::source_state::data::TypeParameterKind::Proposition { .. } => {
                            unsupported_kind = true;
                        }
                    }
                }
                if type_count != arguments.len() {
                    return Err(foreign(
                        id,
                        "generic machine alternative received wrong type argument count",
                    ));
                }
                if unsupported_kind {
                    return unserved_parameters(
                        "application differs from its complete type and const binder roster",
                    );
                }
            }
        }
        if !machine.owned_data.is_empty() {
            return Err(foreign(id, "machine retains retired owned data"));
        }
        if !machine.conformance_bounds.is_empty() && !generic_entry {
            return unserved("conformance bounds on a non-generic machine reading");
        }
        // A `satisfies` clause is an obligation of the machine that states
        // it (`satisfied_requirements`); closed machines, generic templates
        // (which emit their own conformance witness), and rigid callback
        // witnesses are all checked.
        if !machine.satisfies.is_empty()
            && !matches!(
                reading,
                Reading::Closed
                    | Reading::Implementation
                    | Reading::Provider
                    | Reading::GenericEntry
            )
            && !(self.rigid && matches!(reading, Reading::Applied(_)))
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    #[test]
    fn invalid_or_non_machine_declarations_refuse_as_foreign_identity() {
        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let data = symbols
            .insert_children(
                root,
                [(SymbolKind::Data, SymbolNameRef::Static("NotAMachine"))],
            )
            .handle_at(0);
        let typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero machine id");

        let invalid = program
            .declaration(id, SymbolHandle::invalid())
            .expect_err("invalid symbol must refuse as ForeignIdentity");
        assert_eq!(invalid.reason, RefusalReason::ForeignIdentity);

        let wrong_kind = program
            .declaration(id, data)
            .expect_err("non-machine symbol must refuse as ForeignIdentity");
        assert_eq!(wrong_kind.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn machine_shape_classifies_handoff_faults_and_violations() {
        let typed = TypedTrees::default();
        let program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero machine id");
        let base = Machine {
            supply_mode: source_declarations::MachineSupplyMode::CheckedBody,
            body_is_present: true,
            body_status: MachineBodyStatus::Complete,
            ..Default::default()
        };

        let pending_eq = Machine {
            structural_type_equations_pending: true,
            ..base.clone()
        };
        assert_eq!(
            program
                .machine_shape(id, &pending_eq, &Reading::Closed)
                .expect_err("pending type equations must refuse as ForeignIdentity")
                .reason,
            RefusalReason::ForeignIdentity
        );

        let provider_defaults = Machine {
            purpose: MachinePurpose::ProviderDefaults,
            ..base.clone()
        };
        assert_eq!(
            program
                .machine_shape(id, &provider_defaults, &Reading::Closed)
                .expect_err("provider_defaults must reject as Violation")
                .reason,
            RefusalReason::Violation
        );

        let incomplete = Machine {
            body_is_present: false,
            ..base.clone()
        };
        assert_eq!(
            program
                .machine_shape(id, &incomplete, &Reading::Closed)
                .expect_err("incomplete body must reject as Violation")
                .reason,
            RefusalReason::Violation
        );

        // Wrong type-argument count passed to Reading::Applied / Reading::Alternative
        // is an internal/handoff ForeignIdentity rather than an Unsupported construct.
        let mut typed_with_param = TypedTrees::default();
        let params = typed_with_param.data_type_parameters.insert_many([
            crate::source_state::data::TypeParameter {
                symbol: SymbolHandle::invalid(),
                kind: crate::source_state::data::TypeParameterKind::Type,
                bounds: Default::default(),
                name: Default::default(),
            },
        ]);
        let generic_machine = Machine {
            type_parameters: params,
            ..base
        };
        let generic_program = Program::new(&typed_with_param, false);
        assert_eq!(
            generic_program
                .machine_shape(id, &generic_machine, &Reading::Applied(Vec::new()))
                .expect_err("wrong Applied type arity must refuse as ForeignIdentity")
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            generic_program
                .machine_shape(id, &generic_machine, &Reading::Alternative(Vec::new()))
                .expect_err("wrong Alternative type arity must refuse as ForeignIdentity")
                .reason,
            RefusalReason::ForeignIdentity
        );
    }
}
