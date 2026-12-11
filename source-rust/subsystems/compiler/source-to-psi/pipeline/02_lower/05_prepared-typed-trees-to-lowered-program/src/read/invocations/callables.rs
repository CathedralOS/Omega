//! Resolve a stored machine once, keeping its contract separate from its body.
//! Construction only records code selection. The checker later proves every
//! obligation reconstructed from that selection and the published contract.
#![deny(clippy::wildcard_enum_match_arm)]

use super::calls::identity as foreign_identity;
use crate::read::unavailable;

use crate::source_state::callable_values::{MachineValue, RuntimeCallableContractHandle};
use crate::source_state::signature::SignatureContractKind;
use crate::source_state::type_identity::IndexIdentityArgument;
use crate::source_state::types::TypeReferenceNode;
use semantic_vocabulary::{CallableContractId, MachineDescriptorId, MachineId, ScalarType};
use symbols::SymbolKind;
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason};
use terminal_psi::TerminalCallableTermination;

use crate::SourceOrigin;
use crate::body::{Expression, ExpressionKind, Termination, ValueType};
use crate::callables::{CallableContract, MachineSelection};
use crate::read::Program;

impl<'t> Program<'t> {
    /// An alias names the contract, so its signature and clauses form with the
    /// same omission rules as a static requirement. Only a storage position
    /// needs a runtime contract row.
    pub(in crate::read) fn callable_alias_declaration(
        &mut self,
        machine: MachineId,
        source: RuntimeCallableContractHandle,
    ) -> Checked<()> {
        let typed = self.typed;
        typed
            .runtime_callable_contract_identity(source, &[])
            .map_err(|reason| foreign_identity(machine, reason.to_string()))?;
        let signature = &typed.runtime_callable_contract(source).signature;
        // A signature with its own proof parameters is a logical contract
        // only; no executable callable has that type. Read it as one. Any
        // executable use still reads it below and refuses the proof binder.
        let parameters = typed
            .data_type_parameters
            .span_or_empty(signature.type_parameters);
        if parameters.iter().any(|parameter| {
            matches!(
                parameter.kind,
                crate::source_state::data::TypeParameterKind::Proof { .. }
            )
        }) {
            self.theorem_contract(machine, signature)?;
            return Ok(());
        }
        if !parameters.is_empty() {
            // A generic callable alias (`Visitor = machine<T>(item: T) -> T`)
            // introduces its own invocation binders distinct from any enclosing
            // alias binders (`Visitor<T>`). Read its header logically so no
            // type-parameter storage enters a closed compilation closure.
            let next_ordinal = self
                .scope
                .iter()
                .filter_map(|(_, ty)| self.logical_parameter(*ty).map(|rigid| rigid.0 + 1))
                .max()
                .unwrap_or(0);
            let outer_scope = self.scope.clone();
            let outer_source = self.source_scope.clone();
            let outer_rigid = std::mem::replace(&mut self.rigid, true);
            let outer_schema = std::mem::replace(&mut self.reading_schema, true);
            let mut offset = 0u32;
            for parameter in parameters {
                if parameter.kind == crate::source_state::data::TypeParameterKind::Type {
                    self.scope.push((
                        parameter.symbol,
                        ValueType::Rigid(terminal_check_tables::values::RigidType(
                            next_ordinal + offset,
                        )),
                    ));
                    offset += 1;
                }
            }
            let mut source = (*self.source_scope).clone();
            source
                .rigid_parameters
                .extend(parameters.iter().map(|parameter| parameter.symbol));
            self.source_scope = std::sync::Arc::new(source);
            let read = self.applied_requirement_signature(
                machine,
                signature,
                crate::read::machine::RequirementValues::Rigid,
            );
            self.reading_schema = outer_schema;
            self.rigid = outer_rigid;
            self.source_scope = outer_source;
            self.scope = outer_scope;
            read?;
            return Ok(());
        }
        self.declared_requirement_signature(machine, signature, &[])?;
        Ok(())
    }

    /// Runtime storage and boundary requirements both publish a closed contract.
    pub(in crate::read) fn require_closed_callable(
        &self,
        machine: MachineId,
        declared: &crate::source_state::signature::StateSignature,
        position: &str,
    ) -> Checked<()> {
        let typed = self.typed;
        let clauses = typed
            .signature_contracts
            .span(declared.contracts)
            .ok_or_else(|| foreign_identity(machine, "callable has a stale contract span"))?;
        let site = || {
            SourceOrigin::of(
                typed
                    .symbols
                    .symbol_provenance_source_span(declared.symbol)
                    .unwrap_or_default(),
            )
        };
        if let Err(open_axis) = declared.contract_axes.require_closed() {
            return Err(crate::reject(
                machine,
                site(),
                open_axis.closed_position_message(position),
            ));
        }
        if !crate::publication::reach::has_authored_ceiling(typed, machine, declared.symbol)? {
            return Err(crate::reject(
                machine,
                site(),
                language_core::OpenContractAxis::Reaches.closed_position_message(position),
            ));
        }
        let has_crash_routes = clauses
            .iter()
            .any(|clause| matches!(clause.kind, SignatureContractKind::Crashes { .. }));
        if matches!(
            (declared.contract_axes.crashes, has_crash_routes),
            (
                language_core::CrashAxis::Closed(language_core::CrashClauseBound::None),
                false,
            ) | (
                language_core::CrashAxis::Closed(language_core::CrashClauseBound::Routes),
                true,
            )
        ) {
            Ok(())
        } else {
            Err(foreign_identity(
                machine,
                "callable contract crash axis disagrees with its authored clauses",
            ))
        }
    }

    pub(in crate::read) fn callable_type(
        &mut self,
        machine: MachineId,
        source: RuntimeCallableContractHandle,
    ) -> Checked<ScalarType> {
        let typed = self.typed;
        if !typed.runtime_callable_contracts.is_valid(source) {
            return Err(foreign_identity(
                machine,
                "callable type has no current signature",
            ));
        }
        if let Some(contract) = self
            .callables
            .source_contract(source)
            .map_err(|reason| foreign_identity(machine, reason))?
        {
            return Ok(ScalarType::Callable(contract));
        }
        let identity = typed
            .runtime_callable_contract_identity(source, &[])
            .map_err(|reason| foreign_identity(machine, reason.to_string()))?;
        if self.callables.resolving.contains(&source) {
            return Err(unavailable(machine, "recursive runtime callable signature"));
        }
        let declared_contract = typed.runtime_callable_contract(source);
        let declared = &declared_contract.signature;
        let refined_ceiling_closed = !declared.contract_axes.reaches.is_open()
            && typed
                .trait_definition_by_symbol(declared_contract.lexical_owner)
                .is_some_and(|trait_def| trait_def.refines.is_some());
        if !declared.type_parameters.is_empty() {
            return Err(unavailable(
                machine,
                "runtime callable has open static parameters",
            ));
        }
        if refined_ceiling_closed {
            if let Err(open_axis) = declared.contract_axes.require_closed() {
                return Err(crate::reject(
                    machine,
                    SourceOrigin::of(
                        typed
                            .symbols
                            .symbol_provenance_source_span(declared.symbol)
                            .unwrap_or_default(),
                    ),
                    open_axis.closed_position_message("runtime callable"),
                ));
            }
        } else {
            self.require_closed_callable(machine, declared, "runtime callable")?;
        }
        let envelope = self.signature_envelope(machine, declared)?;
        self.callables.resolving.push(source);
        let signature = self.runtime_callable_signature(machine, declared);
        self.callables.resolving.pop();
        let (mut signature, _) = signature?;
        if signature
            .parameters
            .iter()
            .any(|ty| matches!(ty, ValueType::Rigid(_)))
            || matches!(signature.result, Some(ValueType::Rigid(_)))
        {
            return Err(unavailable(
                machine,
                "runtime callable signature retains a rigid type",
            ));
        }
        signature.termination = match &envelope.termination {
            TerminalCallableTermination::NotGuaranteed => Termination::Silent,
            TerminalCallableTermination::Terminates { .. } => Termination::Promised,
        };
        // Equal semantic contracts share a row, after this occurrence has
        // met formation too. A prior alias cannot admit an unsupported field
        // that the normalized type identity does not describe.
        let existing = self
            .callables
            .contracts
            .iter()
            .find_map(|(id, row)| (row.identity == identity).then_some(id));
        let lifetimes = self.machine_lifetimes(declared.symbol);
        let contract = if let Some(id) = existing {
            let substitution = {
                let row = self.callables.contracts.get(id).ok_or_else(|| {
                    foreign_identity(machine, "canonical callable contract lost its retained row")
                })?;
                if lifetimes.len() != row.lifetimes.len() {
                    return Err(Refusal {
                        source_span: None,
                        reason: RefusalReason::ForeignIdentity,
                        site: terminal_check_tables::RefusalSite::Machine(
                            machine,
                            Construct::Machine,
                        ),
                        detail: "equal callable identities lower to different lifetime binders"
                            .to_owned(),
                        obligation: None,
                    });
                }
                if lifetimes.is_empty() {
                    Vec::new()
                } else {
                    lifetimes
                        .iter()
                        .copied()
                        .zip(row.lifetimes.iter().copied())
                        .map(|(own, retained)| {
                            (own, crate::read::regions::Region::Parameter(retained))
                        })
                        .collect()
                }
            };
            // Each occurrence has now formed its own complete signature. Its
            // lifetime formals are alpha-bound, like the scalar/place formals
            // already read by position, so compare in the retained row's frame.
            // Captured regions are absent from this exact own-binder mapping.
            if !substitution.is_empty() {
                for parameter in &mut signature.parameters {
                    *parameter = self.substitute(*parameter, &substitution);
                }
                signature.result = signature
                    .result
                    .map(|result| self.substitute(result, &substitution));
                for borrowed in &mut signature.borrowed {
                    borrowed.regions = self.substituted_regions(borrowed.regions, &substitution);
                }
            }
            let row = self.callables.contracts.get(id).ok_or_else(|| {
                foreign_identity(machine, "canonical callable contract lost its retained row")
            })?;
            if row.signature != signature || row.envelope != envelope {
                return Err(Refusal {
                    source_span: None,
                    reason: RefusalReason::ForeignIdentity,
                    site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
                    detail: "equal callable identities lower to different contracts".to_owned(),
                    obligation: None,
                });
            }
            id
        } else {
            let requirement = typed
                .trait_machine_signature(declared.symbol)
                .map(|_| {
                    typed
                        .runtime_callable_index_identity(
                            source,
                            IndexIdentityArgument::Subject(declared.symbol),
                            &[],
                        )
                        .map_err(|reason| foreign_identity(machine, reason.to_string()))
                })
                .transpose()?;
            self.callables.contracts.push(CallableContract {
                lifetimes,
                identity,
                requirement,
                signature,
                envelope,
            })
        };
        self.callables
            .bind_source(source, contract)
            .map_err(|reason| foreign_identity(machine, reason))?;
        Ok(ScalarType::Callable(contract))
    }

    /// Resolve the exact selected declaration without invoking it or deriving
    /// caller facts from its body. Merely retaining code is not a call edge.
    pub(in crate::read) fn machine_value(
        &mut self,
        machine: MachineId,
        value: &MachineValue,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let typed = self.typed;
        if !typed
            .type_reference_table
            .contains_type_reference(value.type_reference)
        {
            return Err(foreign_identity(
                machine,
                "machine value has no current callable type",
            ));
        }
        let value_type = self.value_type(machine, value.type_reference)?;
        let ValueType::Scalar(ScalarType::Callable(contract), _) = value_type else {
            return Err(foreign_identity(
                machine,
                "machine value without a callable type",
            ));
        };
        let selected = value.selected.symbol;
        if !typed.symbols.symbols().nodes().is_valid(selected) {
            return Err(foreign_identity(
                machine,
                "machine value has no exact selected declaration",
            ));
        }
        if value.selected.const_literal.is_some() || value.selected.evidence_projection.is_some() {
            return Err(foreign_identity(
                machine,
                "machine value is not a closed named selection",
            ));
        }
        if value.selected.application.is_some() && !value.application.is_valid() {
            return Err(foreign_identity(
                machine,
                "machine value lost its closed application",
            ));
        }
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only Machine and State symbols name a concrete callable entry.
        let owner = match typed.symbols.get(selected).kind {
            SymbolKind::Machine => selected,
            SymbolKind::State => typed.symbols.get(selected).parent,
            _ => {
                return Err(foreign_identity(
                    machine,
                    "machine value selects no concrete machine",
                ));
            }
        };
        let (_, entry) = self.declaration(machine, owner)?;
        if selected != owner && selected != entry.symbol {
            return Err(foreign_identity(
                machine,
                "machine value selects another entry state",
            ));
        }
        self.applies_nothing(machine, owner, value.application, &[])?;
        let target = if value.requirement.is_valid()
            && let Some((declaring_trait, _)) = typed.trait_machine_signature(value.requirement)
            && declaring_trait.is_boundary
        {
            self.provider(owner, declaring_trait.symbol, value.requirement)?
        } else {
            self.machine(owner)?
        };
        // A stored selection opens the helper's possible-use boundary: a
        // particular caller cannot narrow the callable's public inputs or
        // supply private body facts to an unknown call of the value.
        if !self
            .fixed_contracts
            .contains(&crate::read::FixedContract::Interface(target))
        {
            self.fixed_contracts
                .push(crate::read::FixedContract::Interface(target));
        }
        let application = typed
            .runtime_machine_value_identity(value, &[])
            .map_err(|reason| foreign_identity(machine, reason.to_string()))?;
        let TypeReferenceNode::Callable {
            contract: contract_source,
        } = typed
            .type_reference_table
            .type_reference(value.type_reference)
        else {
            return Err(foreign_identity(
                machine,
                "machine value lost its exact signature source",
            ));
        };
        let identity = |symbol| {
            typed
                .runtime_callable_index_identity(
                    *contract_source,
                    IndexIdentityArgument::Subject(symbol),
                    &[],
                )
                .map_err(|reason| foreign_identity(machine, reason.to_string()))
        };
        let (conformance, requirement) =
            match (value.conformance.is_valid(), value.requirement.is_valid()) {
                (true, true) => (
                    Some(identity(value.conformance)?),
                    Some(identity(value.requirement)?),
                ),
                (false, true) => (None, Some(identity(value.requirement)?)),
                (false, false) => (None, None),
                (true, false) => {
                    return Err(foreign_identity(
                        machine,
                        "machine value lost its conformance requirement",
                    ));
                }
            };
        if let Some(binding) = &value.requirement_binding
            && binding.trait_arguments.is_empty()
            && typed
                .trait_definition_by_symbol(binding.declaring_trait_symbol)
                .is_some_and(|trait_def| {
                    trait_def.type_parameters.is_empty() && trait_def.lifetime_parameters.is_empty()
                })
        {
            let witness = crate::ConformanceWitness {
                declaring_trait: binding.declaring_trait_symbol,
                requirement: binding.requirement_symbol,
                implementation: owner,
                value_arguments: Vec::new(),
            };
            if !self.conformance_witnesses.contains(&witness) {
                self.conformance_witnesses.push(witness);
            }
        }
        let descriptor = self.selection(contract, target, application, conformance, requirement);
        Ok(Expression {
            call_context: None,
            kind: ExpressionKind::MachineValue {
                contract,
                descriptor,
            },
            result: Some(value_type),
            source,
        })
    }

    fn selection(
        &mut self,
        contract: CallableContractId,
        machine: MachineId,
        application: String,
        conformance: Option<String>,
        requirement: Option<String>,
    ) -> MachineDescriptorId {
        if let Some((descriptor, _)) = self.callables.descriptors.iter().find(|(_, row)| {
            row.contract == contract
                && row.machine == machine
                && row.application == application
                && row.conformance == conformance
                && row.requirement == requirement
        }) {
            return descriptor;
        }
        self.callables.descriptors.push(MachineSelection {
            contract,
            machine,
            application,
            conformance,
            requirement,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::types::TypeReferenceHandle;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    fn machine_id(raw: u64) -> MachineId {
        MachineId::new(raw).expect("nonzero machine id")
    }

    #[test]
    fn callable_type_and_machine_value_report_corrupt_handles_as_foreign_identity() {
        let mut builder = SymbolTableBuilder::new();
        let _root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let mut program = Program::new(&typed, false);
        let id = machine_id(1);

        let stale_contract = RuntimeCallableContractHandle::from_parts(999, 1);
        let missing_sig = program
            .callable_type(id, stale_contract)
            .expect_err("stale runtime callable contract must be ForeignIdentity");
        assert_eq!(missing_sig.reason, RefusalReason::ForeignIdentity);

        let bad_value = program
            .machine_value(
                id,
                &MachineValue {
                    type_reference: TypeReferenceHandle::from_parts(999, 1),
                    ..Default::default()
                },
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            )
            .expect_err("stale machine value type reference must be ForeignIdentity");
        assert_eq!(bad_value.reason, RefusalReason::ForeignIdentity);
    }
}
