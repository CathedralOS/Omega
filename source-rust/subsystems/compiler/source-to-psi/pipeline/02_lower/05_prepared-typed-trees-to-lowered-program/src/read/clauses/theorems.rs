//! A proof header supplies a mathematical implication. Read its complete source
//! contract without registering a runtime callable or borrowing its authority.
use crate::read::refuse_at;

use crate::Unserved;
use crate::body::{Ceiling, CrashCeiling, Qualification, ValueType};
use crate::read::{Program, span};
use crate::source_state::domain::ProofFact;
use crate::source_state::signature::{SignatureContractKind, StateSignature};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, MachineId, PlaceId, ScalarType, ValueId,
};
use terminal_check_tables::Checked;
use terminal_psi::TheoremContract;
use terminal_semantics::theorems::data_subjects::{self, SourceSubject};

fn foreign_at(id: MachineId, detail: impl Into<String>) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(
            id,
            terminal_check_tables::Construct::Machine,
        ),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

pub(crate) struct PreparedTheoremParameter {
    pub(crate) binder: symbols::SymbolHandle,
    pub(crate) source_position: u32,
    pub(crate) carrier_key: Vec<u8>,
    /// The contract's source inputs, one per authored argument of an
    /// application, in header order.
    pub(crate) inputs: Vec<TheoremInput>,
}

/// One source input of a logical contract: a scalar formal, which is one
/// subject, or a plain record formal, which is one subject for each of its
/// scalar fields, in declared order
/// (`terminal_semantics::theorems::data_subjects`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum TheoremInput {
    Scalar(ScalarType),
    /// A sum, one subject of its inductive declaration.
    Sum(semantic_vocabulary::StructuralTypeId),
    Record {
        record: semantic_vocabulary::StructuralTypeId,
        leaves: Vec<(Vec<CanonicalStructuralPathSegment>, ScalarType)>,
    },
}

impl Program<'_> {
    /// One proof argument. Stage 04 closes an instantiated citation into the
    /// machine generated for its arguments; one it leaves open, such as
    /// `lifted::<inner>`, gives the cited theorem its own proof arguments.
    /// Those are read as proof arguments of this same caller, one per proof
    /// parameter of the cited theorem, and stage 06 checks each against that
    /// theorem's own alias.
    pub(in crate::read) fn theorem_argument(
        &mut self,
        id: MachineId,
        argument: &crate::source_state::expression::StaticMachineArgument,
    ) -> Checked<crate::body::ProofSupply> {
        if !(argument.authored_machine_application.is_valid() && argument.application.is_some()) {
            return self
                .theorem_source(id, argument)
                .map(crate::body::ProofSupply::plain);
        }
        let typed = self.typed;
        if argument.const_literal.is_some() || argument.evidence_projection.is_some() {
            return Err(foreign_at(
                id,
                "instantiated theorem citation carries conflicting const or projection metadata",
            ));
        }
        let selection = argument
            .authored_selection
            .and_then(|occurrence| typed.authored_declaration_selections().get(occurrence))
            .ok_or_else(|| foreign_at(id, "proof citation has no exact authored selection"))?;
        if selection.kind()
            != crate::declaration_selection::AuthoredDeclarationSelectionKind::StaticArgument
        {
            return Err(foreign_at(id, "proof citation has another authored role"));
        }
        let target = self.entered_machine(argument.symbol).ok_or_else(|| {
            let origin = typed.symbols.symbol_source_span(argument.symbol).map_or(
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                crate::SourceOrigin::of,
            );
            crate::reject(
                id,
                origin,
                "logical argument is not a named theorem or proof formal",
            )
        })?;
        let machine = self.required_machine(id, target, "named theorem")?;
        let handle = argument.authored_machine_application;
        if !typed
            .expression_table
            .static_machine_application_is_valid(handle)
            || typed
                .expression_table
                .static_machine_application(handle)
                .binding_declaration
                != target
        {
            return Err(foreign_at(
                id,
                "instantiated theorem citation lost its exact retained application",
            ));
        }
        let parameters = typed.machine_type_parameters(machine);
        if parameters.is_empty() {
            return Err(foreign_at(
                id,
                "instantiated theorem citation targets a machine with no static parameters",
            ));
        }
        Self::check_theorem_static_header(id, typed, machine)?;
        let bindings = typed
            .expression_table
            .static_machine_application_bindings(handle);
        let mut instantiation = Vec::with_capacity(parameters.len());
        for parameter in parameters.iter() {
            let mut matching = bindings
                .iter()
                .filter(|binding| binding.parameter == parameter.symbol);
            let (Some(binding), None) = (matching.next(), matching.next()) else {
                return Err(foreign_at(
                    id,
                    "cited theorem's proof parameter has no unique explicit actual",
                ));
            };
            let crate::source_state::static_applications::StaticMachineBindingValue::Proof(inner) =
                &binding.value
            else {
                return Err(foreign_at(
                    id,
                    "cited theorem's proof parameter was supplied with an executable or type binding",
                ));
            };
            // One level: a supply nested inside an instantiation is read with
            // `theorem_source`, which refuses its own instantiation by name.
            instantiation.push(self.theorem_source(id, inner)?);
        }
        self.visible_to(id, target)?;
        Ok(crate::body::ProofSupply {
            source: terminal_psi::TheoremSource::Named(self.machine(target)?),
            instantiation,
        })
    }

    fn check_theorem_static_header(
        id: MachineId,
        typed: &crate::read::TypedTrees,
        machine: &crate::source_state::machine::Machine,
    ) -> Checked<()> {
        if !machine.conformance_bounds.is_empty()
            || typed
                .machine_type_parameters(machine)
                .iter()
                .any(|parameter| {
                    !matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Proof { .. }
                    )
                })
        {
            return Err(refuse_at(
                id,
                Unserved::Call(
                    "instantiated theorem citation needs its complete logical correspondence",
                ),
            ));
        }
        Ok(())
    }

    pub(in crate::read) fn theorem_source(
        &mut self,
        id: MachineId,
        argument: &crate::source_state::expression::StaticMachineArgument,
    ) -> Checked<terminal_psi::TheoremSource> {
        let typed = self.typed;
        if argument.authored_machine_application.is_valid() && argument.application.is_some() {
            return Err(refuse_at(
                id,
                Unserved::Call(
                    "a theorem given its own proof arguments cannot itself be given to another inside a citation",
                ),
            ));
        }
        if argument.evidence_projection.is_some()
            && argument.application.is_none()
            && !argument.authored_machine_application.is_valid()
            && argument.const_literal.is_none()
        {
            return self.stored_theorem(id, argument);
        }
        if !typed.symbols.symbols().nodes().is_valid(argument.symbol) {
            return Err(foreign_at(
                id,
                "proof citation has an invalid symbol handle",
            ));
        }
        if argument.const_literal.is_some() {
            let origin = typed.symbols.symbol_source_span(argument.symbol).map_or(
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                crate::SourceOrigin::of,
            );
            return Err(crate::reject(
                id,
                origin,
                "constant literal cannot supply a logical theorem argument",
            ));
        }
        if argument.application.is_some() != argument.authored_machine_application.is_valid() {
            return Err(foreign_at(
                id,
                "proof citation has an incomplete retained static application",
            ));
        }
        debug_assert!(argument.evidence_projection.is_none());
        if argument.type_reference.is_valid() {
            let retained = typed
                .static_operand_from_type_reference(argument.type_reference)
                .map_err(|reason| foreign_at(id, reason))?;
            if retained.symbol != argument.symbol
                || retained.application.is_some()
                || retained.authored_machine_application.is_valid()
                || retained.const_literal.is_some()
                || retained.evidence_projection.is_some()
            {
                return Err(foreign_at(
                    id,
                    "proof citation differs from its retained source operand",
                ));
            }
        }
        // A proof formal is a binder of the caller's own header, not a
        // declaration selected by name, so resolution records no selection
        // for it. Its binder identifies it exactly; a recorded selection must
        // still name that binder.
        if typed.proof_parameter_contract(argument.symbol).is_some() {
            if let Some(occurrence) = argument.authored_selection {
                let selection = typed
                    .authored_declaration_selections()
                    .get(occurrence)
                    .ok_or_else(|| {
                        foreign_at(id, "proof citation has no exact authored selection")
                    })?;
                if selection.kind()
                    != crate::declaration_selection::AuthoredDeclarationSelectionKind::StaticArgument
                    || selection
                        .target()
                        .as_resolved()
                        .is_none_or(|selected| selected.selected_symbol() != argument.symbol)
                {
                    return Err(foreign_at(
                        id,
                        "forwarded theorem selection names another parameter",
                    ));
                }
            }
            let mut formals = self
                .theorem_parameters
                .iter()
                .zip(&self.theorem_parameter_sources)
                .filter(|(formal, source)| {
                    formal.machine == id && source.binder == argument.symbol
                });
            let position = formals
                .next()
                .map(|(formal, _)| formal.proof_position)
                .ok_or_else(|| {
                    foreign_at(id, "forwarded theorem is outside the exact caller header")
                })?;
            if formals.next().is_some() {
                return Err(foreign_at(
                    id,
                    "forwarded theorem has ambiguous caller identity",
                ));
            }
            return Ok(terminal_psi::TheoremSource::Formal(position));
        }
        let selection = argument
            .authored_selection
            .and_then(|occurrence| typed.authored_declaration_selections().get(occurrence))
            .ok_or_else(|| foreign_at(id, "proof citation has no exact authored selection"))?;
        if selection.kind()
            != crate::declaration_selection::AuthoredDeclarationSelectionKind::StaticArgument
        {
            return Err(foreign_at(id, "proof citation has another authored role"));
        }
        self.static_argument_selections(id, argument)?;
        let target = self.entered_machine(argument.symbol).ok_or_else(|| {
            let origin = typed.symbols.symbol_source_span(argument.symbol).map_or(
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                crate::SourceOrigin::of,
            );
            crate::reject(
                id,
                origin,
                "logical argument is not a named theorem or proof formal",
            )
        })?;
        let machine = self.required_machine(id, target, "named theorem")?;
        // A theorem with proof parameters of its own may be cited without
        // them when the expected contract declares the same ones in its own
        // header; stage 06 checks that correspondence and refuses any other.
        Self::check_theorem_static_header(id, typed, machine)?;
        self.visible_to(id, target)?;
        // This retains the cited body's independent checking obligation. No
        // call, descriptor or code-selection identity is produced for it.
        self.machine(target).map(terminal_psi::TheoremSource::Named)
    }

    /// `CONSTANT.field` or `local.field` cites the machine a record stores in
    /// a callable field ([callable-field evidence](wiki/spec/language/machine_values.md#invocation-storage-and-evidence)).
    /// A constant has one possible selection, the one its checked
    /// materialized value names, and an immutable local has the one its
    /// initializer names, so that selection's evidence covers every use; the
    /// citation executes no callback. Any other receiver, such as a formal or
    /// a mutable local, may hold another selection its type allows and is
    /// refused by name.
    fn stored_theorem(
        &mut self,
        id: MachineId,
        argument: &crate::source_state::expression::StaticMachineArgument,
    ) -> Checked<terminal_psi::TheoremSource> {
        use crate::source_state::expression::ExpressionNode;
        let typed = self.typed;
        let projection = argument
            .evidence_projection
            .as_ref()
            .expect("stored_theorem is only called with an evidence_projection");
        let mut visited = Vec::new();
        let literal =
            self.resolve_stored_record_symbol(id, projection.term_symbol, &mut visited)?;
        if literal.case_name.is_some() {
            let origin = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
            return Err(crate::reject(
                id,
                origin,
                "stored theorem citation reads a field of a constant that is not a record",
            ));
        }
        let mut fields = typed
            .expression_table
            .struct_fields(literal.fields)
            .iter()
            .filter(|field| field.name == projection.member);
        let (Some(field), None) = (fields.next(), fields.next()) else {
            return Err(foreign_at(
                id,
                "stored theorem citation names no unique field of the constant",
            ));
        };
        let ExpressionNode::MachineValue(value) =
            (typed.expression_table.expression_is_valid(field.value))
                .then(|| typed.expression_table.expression(field.value))
                .ok_or_else(|| foreign_at(id, "stored theorem citation lost its stored value"))?
        else {
            let origin = crate::SourceOrigin::of(typed.expression_table.source_span(field.value));
            return Err(crate::reject(
                id,
                origin,
                "stored theorem citation names a field that holds no machine selection",
            ));
        };
        // A machine value in a body carries the application its selection was
        // read at; one that supplies nothing is the plain selection.
        let supplies_arguments = value.application.is_valid()
            && (!typed
                .expression_table
                .static_machine_application_is_valid(value.application)
                || {
                    let application = typed
                        .expression_table
                        .static_machine_application(value.application);
                    !application.arguments.is_empty() || !application.bindings.is_empty()
                });
        if supplies_arguments
            || value.conformance.is_valid()
            || value.requirement.is_valid()
            || value.selected.application.is_some()
            || value.selected.const_literal.is_some()
            || value.selected.evidence_projection.is_some()
        {
            return Err(refuse_at(
                id,
                Unserved::Call(
                    "stored theorem citation selects a conformance member or static application",
                ),
            ));
        }
        let target = self.entered_machine(value.selected.symbol).ok_or_else(|| {
            let origin = crate::SourceOrigin::of(typed.expression_table.source_span(field.value));
            crate::reject(
                id,
                origin,
                "stored theorem citation selects no named theorem",
            )
        })?;
        let machine = self.required_machine(id, target, "named theorem")?;
        if !typed.machine_type_parameters(machine).is_empty()
            || !machine.conformance_bounds.is_empty()
        {
            return Err(refuse_at(
                id,
                Unserved::Call(
                    "stored theorem citation selects a theorem with parameters of its own",
                ),
            ));
        }
        self.visible_to(id, target)?;
        // As for a named citation, this retains the selected body's own
        // checking obligation and produces no call or descriptor.
        self.machine(target).map(terminal_psi::TheoremSource::Named)
    }

    /// Follow a constant, immutable local, or nested member projection chain
    /// back to the record literal that defines its stored field values.
    fn resolve_stored_record_symbol<'a>(
        &'a self,
        id: MachineId,
        receiver: symbols::SymbolHandle,
        visited: &mut Vec<symbols::SymbolHandle>,
    ) -> Checked<&'a crate::source_state::expression::TableStructLiteral> {
        let typed = self.typed;
        if !typed.symbols.symbols().nodes().is_valid(receiver) {
            return Err(foreign_at(
                id,
                "stored theorem citation reads a field of a value with no binding",
            ));
        }
        if visited.contains(&receiver) {
            return Err(foreign_at(
                id,
                "stored theorem citation follows a cyclic local initializer",
            ));
        }
        visited.push(receiver);
        let initializer = if let Some(constant) = typed.const_declaration_by_symbol(receiver) {
            let initializer = constant.materialized_initializer;
            (constant.evaluated_value.is_some()
                && typed.expression_table.expression_is_valid(initializer))
            .then_some(initializer)
            .ok_or_else(|| {
                foreign_at(
                    id,
                    "stored theorem citation reads a constant without its evaluated value",
                )
            })?
        } else {
            typed
                .immutable_local_initializer(receiver)
                .filter(|initializer| typed.expression_table.expression_is_valid(*initializer))
                .ok_or_else(|| {
                    let origin = typed.symbols.symbol_source_span(receiver).map_or(
                        crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                        crate::SourceOrigin::of,
                    );
                    crate::reject(
                        id,
                        origin,
                        "stored theorem citation reads a field of a value other than a constant or an immutable local; only those have one possible selection",
                    )
                })?
        };
        let resolved = self.resolve_stored_record_expr(id, initializer, visited);
        visited.pop();
        resolved
    }

    fn resolve_stored_record_expr<'a>(
        &'a self,
        id: MachineId,
        initializer: crate::source_state::expression::ExpressionHandle,
        visited: &mut Vec<symbols::SymbolHandle>,
    ) -> Checked<&'a crate::source_state::expression::TableStructLiteral> {
        use crate::source_state::expression::ExpressionNode;
        let typed = self.typed;
        if !typed.expression_table.expression_is_valid(initializer) {
            return Err(foreign_at(
                id,
                "stored theorem citation lost its record initializer",
            ));
        }
        match typed.expression_table.expression(initializer) {
            ExpressionNode::StructLiteral(literal) => Ok(literal),
            ExpressionNode::Name(path) if path.members.len() == 1 => {
                self.resolve_stored_record_symbol(id, path.symbol, visited)
            }
            ExpressionNode::Member(member) => {
                let outer = self.resolve_stored_record_expr(id, member.receiver, visited)?;
                if outer.case_name.is_some() {
                    let origin =
                        crate::SourceOrigin::of(typed.expression_table.source_span(initializer));
                    return Err(crate::reject(
                        id,
                        origin,
                        "stored theorem citation reads a field of a constant that is not a record",
                    ));
                }
                let mut fields = typed
                    .expression_table
                    .struct_fields(outer.fields)
                    .iter()
                    .filter(|field| field.name == member.member);
                let (Some(field), None) = (fields.next(), fields.next()) else {
                    return Err(foreign_at(
                        id,
                        "stored theorem citation names no unique nested field of the constant",
                    ));
                };
                self.resolve_stored_record_expr(id, field.value, visited)
            }
            _ => {
                let origin =
                    crate::SourceOrigin::of(typed.expression_table.source_span(initializer));
                Err(crate::reject(
                    id,
                    origin,
                    "stored theorem citation reads a field of a value whose initializer names no one record",
                ))
            }
        }
    }

    pub(crate) fn publish_theorem_parameters(
        &self,
        module: &mut terminal_psi::TerminalModule,
    ) -> Checked<()> {
        if self.theorem_parameters.is_empty() && self.theorem_parameter_sources.is_empty() {
            return Ok(());
        }
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let published = (|| {
            if self.theorem_parameters.len() != self.theorem_parameter_sources.len() {
                return Err(foreign_at(
                    MachineId::new(1).expect("nonzero diagnostic"),
                    "logical theorem parameters lost their source correspondence",
                ));
            }
            const PREFIX: &str = "mathematical-proof:";
            const HEX: &[u8; 16] = b"0123456789abcdef";
            let mut name = String::new();
            for (parameter, source) in self
                .theorem_parameters
                .iter()
                .zip(&self.theorem_parameter_sources)
            {
                // Only the complete implication identifies a Strict proof type.
                // The cited declaration and its derivation remain separate.
                name.clear();
                name.reserve(PREFIX.len() + source.carrier_key.len() * 2);
                name.push_str(PREFIX);
                for &byte in &source.carrier_key {
                    name.push(HEX[(byte >> 4) as usize] as char);
                    name.push(HEX[(byte & 0x0f) as usize] as char);
                }
                let identity = identities.intern(&name);
                if let Some(carrier) = module
                    .types
                    .mathematical_carriers
                    .iter()
                    .find(|row| row.type_identity == identity)
                {
                    assert_eq!(
                        carrier.carrier_key, source.carrier_key,
                        "hex identity encodes carrier_key injectively"
                    );
                } else {
                    module.types.mathematical_carriers.push(
                        terminal_psi::TerminalMathematicalCarrier {
                            type_identity: identity,
                            carrier_key: source.carrier_key.clone(),
                        },
                    );
                }
                let slot = usize::try_from(parameter.machine.get() - 1).map_err(|_| {
                    foreign_at(
                        parameter.machine,
                        "logical theorem owner is outside the module",
                    )
                })?;
                let machine = module
                    .machines
                    .get_mut(slot)
                    .filter(|machine| machine.id == parameter.machine)
                    .ok_or_else(|| {
                        foreign_at(
                            parameter.machine,
                            "logical theorem owner is outside the module",
                        )
                    })?;
                if machine.contract.erased_proof_formals.len() != parameter.proof_position as usize
                {
                    return Err(foreign_at(
                        parameter.machine,
                        "logical theorem formal differs from its complete ordered header",
                    ));
                }
                machine
                    .contract
                    .erased_proof_formals
                    .push(terminal_psi::ErasedProofFormal {
                        source: terminal_psi::ProofFormalSource::GenericParameter(
                            source.source_position,
                        ),
                        type_identity: identity,
                    });
                module
                    .proofs
                    .theorem_parameters
                    .push(terminal_psi::TheoremParameter {
                        machine: parameter.machine,
                        proof_position: parameter.proof_position,
                        contract: parameter.contract.clone(),
                    });
            }
            module
                .types
                .mathematical_carriers
                .sort_unstable_by_key(|row| row.type_identity);
            module
                .proofs
                .theorem_parameters
                .sort_unstable_by_key(|row| (row.machine, row.proof_position));
            Ok(())
        })();
        module.identities = identities.build();
        published
    }

    pub(in crate::read) fn read_theorem_parameters(
        &mut self,
        id: MachineId,
        machine: &crate::source_state::machine::Machine,
    ) -> Checked<()> {
        let typed = self.typed;
        let type_parameters = typed.machine_type_parameters(machine);
        if type_parameters.is_empty() {
            return Ok(());
        }
        let mut prepared = Vec::new();
        let mut parameters = Vec::new();
        for (position, parameter) in type_parameters.iter().enumerate() {
            let crate::source_state::data::TypeParameterKind::Proof { contract } = &parameter.kind
            else {
                continue;
            };
            let (contract, carrier_key, inputs) = self.theorem_contract(id, contract)?;
            let overflow = || foreign_at(id, "theorem header position overflow");
            parameters.push(terminal_psi::TheoremParameter {
                machine: id,
                proof_position: u32::try_from(parameters.len()).map_err(|_| overflow())?,
                contract,
            });
            prepared.push(PreparedTheoremParameter {
                binder: parameter.symbol,
                source_position: u32::try_from(position).map_err(|_| overflow())?,
                carrier_key,
                inputs,
            });
        }
        self.theorem_parameters.extend(parameters);
        self.theorem_parameter_sources.extend(prepared);
        Ok(())
    }

    /// The initial scalar denotation admits no live storage relationship,
    /// membership authority, executable result or unread operational promise.
    /// Other theorem shapes remain unavailable until their full correspondence
    /// can be retained; a resultless signature alone is not logical evidence.
    pub(in crate::read) fn theorem_contract(
        &mut self,
        id: MachineId,
        source: &StateSignature,
    ) -> Checked<(TheoremContract, Vec<u8>, Vec<TheoremInput>)> {
        let unavailable = |reason| refuse_at(id, Unserved::Declaration(reason));
        let typed = self.typed;
        // The contract's own proof parameters belong to its header:
        // mathematical_bindings.md, "If the contract itself takes a proof
        // parameter, that parameter belongs to the contract's own header."
        // Each states a complete contract with none of its own.
        let own = typed
            .data_type_parameters
            .span(source.type_parameters)
            .ok_or_else(|| foreign_at(id, "logical theorem contract has a stale header span"))?;
        let mut proof_parameters = Vec::with_capacity(own.len());
        for parameter in own {
            let crate::source_state::data::TypeParameterKind::Proof { contract } = &parameter.kind
            else {
                return Err(unavailable(
                    "logical theorem contract declares a static parameter that is not a proof",
                ));
            };
            let (nested, _, _) = self.theorem_contract(id, contract)?;
            if !nested.proof_parameters.is_empty() {
                return Err(unavailable(
                    "a logical contract's proof parameter takes proof parameters of its own",
                ));
            }
            proof_parameters.push(nested);
        }
        // Its scalar telescope and clauses are read without those binders,
        // which no clause can name.
        let unbound;
        let source = if source.type_parameters.is_empty() {
            source
        } else {
            unbound = StateSignature {
                type_parameters: arena::HandleSpan::empty(),
                ..source.clone()
            };
            &unbound
        };
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        if source.return_type.is_valid() {
            return Err(crate::reject(
                id,
                no_span,
                "logical theorem contract cannot declare a runtime return type",
            ));
        }
        if source.suspends
            || source.blocks
            || source.service_reach_is_installation_bound
            || !source.native_callback_parameters.is_empty()
        {
            return Err(crate::reject(
                id,
                no_span,
                "logical theorem contract cannot declare operational suspension, blocking, service reach, or native callbacks",
            ));
        }
        if matches!(
            &source.termination_guarantee,
            source_declarations::TerminationGuarantee::NoGuarantee
        ) {
            return Err(crate::reject(
                id,
                no_span,
                "logical theorem contract must guarantee termination",
            ));
        }
        if source.is_default {
            return Err(crate::reject(
                id,
                no_span,
                "logical theorem contract cannot be a default state",
            ));
        }
        if !source.lifetime_parameters.is_empty()
            || !source.conformance_bounds.is_empty()
            || !matches!(
                &source.termination_guarantee,
                source_declarations::TerminationGuarantee::Terminates { premises }
                    if premises.is_empty()
            )
        {
            return Err(unavailable(
                "logical theorem contract needs its complete non-scalar correspondence",
            ));
        }
        let parameters = typed.state_signature_parameters(source);
        if parameters.iter().any(|parameter| parameter.is_mutable) {
            return Err(crate::reject(
                id,
                no_span,
                "logical theorem contract cannot declare mutable parameters",
            ));
        }
        if parameters
            .iter()
            .any(|parameter| parameter.is_const || parameter.relevance.is_erased())
        {
            return Err(unavailable(
                "logical theorem input is not a fixed mathematical subject",
            ));
        }
        for contract in span(
            |span| typed.signature_contracts.span(span),
            source.contracts,
            id,
            "theorem contract span",
        )? {
            if contract.binding.is_some()
                || matches!(
                    contract.kind,
                    SignatureContractKind::EnsuresForResultCase { .. }
                        | SignatureContractKind::Crashes { .. }
                )
            {
                return Err(crate::reject(
                    id,
                    no_span,
                    "logical theorem contract cannot declare result bindings, result-case guarantees, or crash clauses",
                ));
            }
            if span(
                |span| typed.proof_facts.span(span),
                contract.facts,
                id,
                "theorem premise span",
            )?
            .iter()
            .any(|fact| !matches!(fact, ProofFact::Expression(_)))
            {
                return Err(unavailable(
                    "logical theorem clause carries a result, membership or operational obligation",
                ));
            }
        }
        let (signature, _) = self.declared_requirement_signature(id, source, &[])?;
        if signature.result.is_some()
            || matches!(&signature.reaches, Ceiling::Authored(entries) if !entries.is_empty())
            || matches!(&signature.invokes, Ceiling::Authored(entries) if !entries.is_empty())
            || matches!(&signature.crashes, CrashCeiling::Authored(routes) if !routes.is_empty())
        {
            return Err(crate::reject(
                id,
                no_span,
                "logical theorem contract cannot promise executable results, service reach, invocations, or crashes",
            ));
        }
        if signature
            .borrowed
            .iter()
            .any(|borrow| borrow.access != language_core::ReferenceAccess::Shared)
        {
            return Err(crate::reject(
                id,
                no_span,
                "logical theorem contract cannot take `@mutable` or `@write` borrows",
            ));
        }
        if !signature.borrowed.is_empty()
            || !signature.erased.is_empty()
            || !signature.membership_requires.is_empty()
            || signature.has_structural_guarantees()
            || signature.ranking.is_some()
        {
            return Err(unavailable(
                "logical evidence cannot supply executable outcomes or authority",
            ));
        }
        // A clause names scalar formal `i` as value `i + 1` and the `k`th
        // record formal as place `k + 1` (`contracts::formal_place`).
        let mut inputs = Vec::with_capacity(signature.parameters.len());
        let mut sources = Vec::with_capacity(signature.parameters.len());
        let mut structural_count = 0u64;
        for (position, parameter) in signature.parameters.iter().enumerate() {
            match parameter {
                ValueType::Scalar(scalar_type, Qualification::NONE) => {
                    sources.push(SourceSubject::Scalar {
                        id: ValueId::new(position as u64 + 1)
                            .expect("allocated theorem scalar input"),
                        scalar_type: *scalar_type,
                    });
                    inputs.push(TheoremInput::Scalar(*scalar_type));
                }
                ValueType::Record(record, Qualification::NONE, _)
                    if matches!(
                        self.data_type(id, *record)?.shape,
                        crate::StorageShape::Sum(_)
                    ) =>
                {
                    // A sum is one subject, a value of its inductive
                    // declaration; a clause names it by its formal place.
                    structural_count += 1;
                    let place =
                        PlaceId::new(structural_count).expect("allocated theorem sum input");
                    self.sum_shape(id, *record)?;
                    sources.push(SourceSubject::Sum {
                        place,
                        structural_type: *record,
                    });
                    inputs.push(TheoremInput::Sum(*record));
                }
                ValueType::Record(record, Qualification::NONE, _) => {
                    let data_subjects::RecordSubject { leaves, invariants } =
                        self.record_subject(id, *record)?;
                    structural_count += 1;
                    let place =
                        PlaceId::new(structural_count).expect("allocated theorem record input");
                    sources.push(SourceSubject::Record {
                        place,
                        leaves: leaves.clone(),
                        invariants,
                    });
                    inputs.push(TheoremInput::Record {
                        record: *record,
                        leaves,
                    });
                }
                _ => {
                    return Err(unavailable(
                        "logical theorem input needs its complete fixed scalar carrier, plain record or sum",
                    ));
                }
            }
        }
        let mut contract =
            data_subjects::flatten(&sources, &signature.requires, &signature.ensures)
                .map_err(unavailable)?;
        for formal in &contract.parameters {
            let scalar_type = formal.scalar_type;
            if !matches!(scalar_type, ScalarType::Boolean | ScalarType::IeeeFloat(_))
                && !matches!(scalar_type, ScalarType::Integer(integer) if integer.bits().is_some())
            {
                return Err(unavailable(
                    "logical theorem input has no closed-width integer, float or Boolean denotation",
                ));
            }
        }
        contract.proof_parameters = proof_parameters;
        let declared = |sum| {
            self.sum_shape(id, sum)
                .map_err(|_| "logical contract's sum subject has no checked declaration")
        };
        let expected = terminal_semantics::theorems::contract_type(
            &contract,
            &declared,
            &mut proof_admission::Budget::default(),
        )
        .map_err(unavailable)?;
        let carrier_key = terminal_codec::theorem_implication_key(
            &expected.arena,
            &proof_admission::MathematicalProofEvidence {
                signature: expected.signature,
                level_arity: 0,
                context: Vec::new(),
                term: expected.ty,
                expected: expected.ty,
            },
        )
        .map_err(|_| {
            foreign_at(
                id,
                "logical theorem type has no canonical portable identity",
            )
        })?;
        Ok((contract, carrier_key, inputs))
    }

    /// A sum's cases and their fields, as Terminal Psi will publish them
    /// (`data_subjects::sum_shape`): each a relevant plain scalar payload or
    /// the sum itself. Anything else is refused by name.
    fn sum_shape(
        &self,
        id: MachineId,
        sum: semantic_vocabulary::StructuralTypeId,
    ) -> Checked<proof_admission::DataSubjectShape> {
        let declared = self.data_type(id, sum)?;
        let crate::StorageShape::Sum(cases) = &declared.shape else {
            return Err(foreign_at(id, "logical sum subject is not a sum"));
        };
        if !declared.requires.is_empty() || !declared.erased.is_empty() {
            return Err(refuse_at(
                id,
                Unserved::Declaration("logical sum subject has an invariant or an erased payload"),
            ));
        }
        let mut shape = proof_admission::DataSubjectShape {
            structural_type: sum,
            cases: Vec::with_capacity(cases.len()),
        };
        for case in cases {
            let mut fields = Vec::with_capacity(case.fields.len());
            for field in &case.fields {
                let kind = match field.value_type {
                    ValueType::Scalar(scalar, Qualification::NONE) => {
                        proof_admission::DataFieldShape::Scalar(scalar)
                    }
                    ty if ty == ValueType::record(sum) => {
                        proof_admission::DataFieldShape::Recursive
                    }
                    _ => {
                        return Err(refuse_at(
                            id,
                            Unserved::Declaration(
                                "logical sum subject has a payload that is not a scalar or itself",
                            ),
                        ));
                    }
                };
                fields.push((field.id, kind));
            }
            shape.cases.push((case.id, fields));
        }
        Ok(shape)
    }

    /// A plain record's scalar fields, in declared order and with a nested
    /// plain record's fields in its place, and the data invariants of the
    /// record and each nested record, as Terminal Psi will publish them
    /// (`data_subjects::record_subject`).
    fn record_subject(
        &self,
        id: MachineId,
        record: semantic_vocabulary::StructuralTypeId,
    ) -> Checked<data_subjects::RecordSubject> {
        assert_eq!(
            crate::body::self_place(),
            Some(data_subjects::invariant_self()),
            "record invariant self place agrees with data_subjects::invariant_self"
        );
        let mut subject = data_subjects::RecordSubject {
            leaves: Vec::new(),
            invariants: Vec::new(),
        };
        let mut prefix = Vec::new();
        self.collect_record_subject(id, record, &mut prefix, &mut subject)?;
        Ok(subject)
    }

    fn collect_record_subject(
        &self,
        id: MachineId,
        record: semantic_vocabulary::StructuralTypeId,
        prefix: &mut Vec<CanonicalStructuralPathSegment>,
        subject: &mut data_subjects::RecordSubject,
    ) -> Checked<()> {
        let declared = self.data_type(id, record)?;
        let crate::StorageShape::Record(fields) = &declared.shape else {
            return Err(refuse_at(
                id,
                Unserved::Declaration("logical data subject is not a plain record"),
            ));
        };
        subject.invariants.reserve(declared.requires.len());
        for clause in &declared.requires {
            subject.invariants.push((prefix.clone(), clause.clone()));
        }
        for field in fields {
            let at = CanonicalStructuralPathSegment::Field(field.id);
            match field.value_type {
                ValueType::Scalar(scalar, Qualification::NONE) => {
                    let mut path = Vec::with_capacity(prefix.len() + 1);
                    path.extend_from_slice(prefix);
                    path.push(at);
                    subject.leaves.push((path, scalar));
                }
                ValueType::Record(child, Qualification::NONE, _) => {
                    prefix.push(at);
                    let result = self.collect_record_subject(id, child, prefix, subject);
                    prefix.pop();
                    result?;
                }
                _ => {
                    return Err(refuse_at(
                        id,
                        Unserved::Declaration(
                            "logical data subject has a field that is not a plain scalar",
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Read and record a mathematical-evidence field citation in a record or
    /// operation-record literal (`wiki/spec/proofs/mathematical_bindings.md`,
    /// "Logical hypotheses and machine use"). Stage 06 verifies the cited
    /// machine establishes the declared mathematical type for every admitted
    /// input without extra premises or operational work.
    pub(in crate::read) fn read_evidence_field_citation(
        &mut self,
        id: MachineId,
        field_name: &str,
        math_type: crate::source_state::mathematical::MathematicalTypeHandle,
        initializer: crate::source_state::expression::ExpressionHandle,
        sibling_operations: &[(symbols::SymbolHandle, symbols::SymbolHandle)],
    ) -> Checked<()> {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::mathematical::MathematicalType;
        let typed = self.typed;
        let source_span = typed.expression_table.source_span(initializer);
        let initializer_origin = crate::SourceOrigin::of(source_span);
        let source_span = (source_span.span.start < source_span.span.end).then_some(source_span);
        let cited_symbol = match typed.expression_table.expression(initializer) {
            ExpressionNode::Name(path) if path.symbol.is_valid() => {
                self.entered_machine(path.symbol).ok_or_else(|| {
                    crate::reject(
                        id,
                        initializer_origin,
                        "mathematical evidence field initializer must cite a checked machine",
                    )
                })?
            }
            _ => {
                return Err(crate::reject(
                    id,
                    initializer_origin,
                    "mathematical evidence field initializer must cite a checked machine",
                ));
            }
        };
        self.visible_to(id, cited_symbol)?;
        let cited = self.machine(cited_symbol)?;

        // Peel dependent arrow binders `(x: T) -> ... -> P(x) -> ... -> codomain`.
        // Value domains bind formal subjects (scalars in `bound`, records/sums in
        // `slots` matching `formal_place` numbering); proposition domains
        // (`MathematicalType::Application`) accumulate as `requires` premises in
        // lexical scope over the binders already introduced.
        let previous_siblings =
            std::mem::replace(&mut self.sibling_operations, sibling_operations.to_vec());
        let owner_symbol = self.machine_symbol(id).unwrap_or(cited_symbol);
        let peeled = (|| -> Checked<_> {
            let mut sources = Vec::new();
            let mut bound = Vec::new();
            let mut slots = Vec::new();
            let mut premises = Vec::new();
            let mut value_position = 0u64;
            let mut structural_count = 0u64;
            let mut current = math_type;
            while typed.mathematical_types.is_valid(current) {
                match *typed.mathematical_type(current) {
                    MathematicalType::Arrow {
                        binder,
                        domain,
                        codomain,
                    } => {
                        if !typed.mathematical_types.is_valid(domain) {
                            return Err(foreign_at(
                                id,
                                "mathematical evidence field arrow has no formed domain",
                            ));
                        }
                        match *typed.mathematical_type(domain) {
                            MathematicalType::Ordinary(domain_ref) => {
                                let domain_type = self.value_type(id, domain_ref)?;
                                let binder_symbol =
                                    binder.unwrap_or_else(symbols::SymbolHandle::invalid);
                                value_position += 1;
                                match domain_type {
                                    ValueType::Scalar(scalar_type, Qualification::NONE) => {
                                        let value_id = ValueId::new(value_position)
                                            .expect("allocated evidence scalar input");
                                        sources.push(SourceSubject::Scalar {
                                            id: value_id,
                                            scalar_type,
                                        });
                                        if binder_symbol.is_valid() {
                                            bound.push((
                                                binder_symbol,
                                                semantic_vocabulary::ScalarTerm::value(
                                                    value_id,
                                                    scalar_type,
                                                ),
                                            ));
                                        }
                                    }
                                    ValueType::Record(record, Qualification::NONE, _)
                                        if matches!(
                                            self.data_type(id, record)?.shape,
                                            crate::StorageShape::Sum(_)
                                        ) =>
                                    {
                                        structural_count += 1;
                                        let place = PlaceId::new(structural_count)
                                            .expect("nonzero evidence sum input");
                                        self.sum_shape(id, record)?;
                                        sources.push(SourceSubject::Sum {
                                            place,
                                            structural_type: record,
                                        });
                                        slots.push(crate::read::Slot {
                                            symbol: binder_symbol,
                                            value_type: domain_type,
                                            assignable: false,
                                            homed: false,
                                            erased: false,
                                            borrowed: None,
                                            borrowed_regions: crate::body::Regions::NONE,
                                        });
                                    }
                                    ValueType::Record(record, Qualification::NONE, _) => {
                                        structural_count += 1;
                                        let place = PlaceId::new(structural_count)
                                            .expect("nonzero evidence record input");
                                        let data_subjects::RecordSubject { leaves, invariants } =
                                            self.record_subject(id, record)?;
                                        sources.push(SourceSubject::Record {
                                            place,
                                            leaves,
                                            invariants,
                                        });
                                        slots.push(crate::read::Slot {
                                            symbol: binder_symbol,
                                            value_type: domain_type,
                                            assignable: false,
                                            homed: false,
                                            erased: false,
                                            borrowed: None,
                                            borrowed_regions: crate::body::Regions::NONE,
                                        });
                                    }
                                    _ => {
                                        return Err(refuse_at(
                                            id,
                                            Unserved::Call(
                                                "mathematical evidence input needs a fixed scalar, plain record, or sum type",
                                            ),
                                        ));
                                    }
                                }
                            }
                            MathematicalType::Application { .. } => {
                                let scope = crate::read::contracts::ClauseScope {
                                    slots: &slots,
                                    values: &[],
                                    bound: &bound,
                                    owner: owner_symbol,
                                    result: crate::read::contracts::ResultTerm::Absent(
                                        "result in a mathematical evidence field premise",
                                    ),
                                    subject: None,
                                    formal_fields: true,
                                    logical: None,
                                };
                                let premise = self
                                    .read_mathematical_codomain_proposition(id, &scope, domain)?;
                                premises.push(premise);
                            }
                            MathematicalType::Arrow { .. } => {
                                return Err(refuse_at(
                                    id,
                                    Unserved::Call(
                                        "mathematical evidence field arrow domain must be a value type or proposition",
                                    ),
                                ));
                            }
                        }
                        current = codomain;
                    }
                    _ => break,
                }
            }
            let scope = crate::read::contracts::ClauseScope {
                slots: &slots,
                values: &[],
                bound: &bound,
                owner: owner_symbol,
                result: crate::read::contracts::ResultTerm::Absent(
                    "result in a mathematical evidence field type",
                ),
                subject: None,
                formal_fields: true,
                logical: None,
            };
            let codomain = self.read_mathematical_codomain_proposition(id, &scope, current)?;
            Ok((sources, premises, codomain))
        })();
        self.sibling_operations = previous_siblings;
        let (sources, premises, codomain) = peeled?;

        let expected = data_subjects::flatten(&sources, &premises, &[codomain])
            .map_err(|reason| refuse_at(id, Unserved::Call(reason)))?;
        self.evidence_field_citations
            .push(terminal_check_tables::EvidenceFieldCitation {
                owner: id,
                field_name: field_name.to_owned(),
                expected,
                cited,
                source_span,
            });
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use terminal_check_tables::RefusalReason::ForeignIdentity;

    #[test]
    fn theorem_header_and_publication_report_corrupt_handoffs_as_foreign_identity() {
        let id = MachineId::new(1).unwrap();
        let typed = TypedTrees::default();
        let mut program = Program::new(&typed, false);

        // Stale non-empty type_parameters span in StateSignature reports ForeignIdentity.
        let stale = StateSignature {
            type_parameters: arena::HandleSpan::from_parts(arena::Handle::from_parts(0, 1), 1),
            ..Default::default()
        };
        let refusal = program.theorem_contract(id, &stale).unwrap_err();
        assert_eq!(refusal.reason, ForeignIdentity);

        // Mismatched theorem_parameters / theorem_parameter_sources reports ForeignIdentity.
        program
            .theorem_parameters
            .push(terminal_psi::TheoremParameter {
                machine: id,
                proof_position: 0,
                contract: TheoremContract {
                    parameters: Vec::new(),
                    data_subjects: Vec::new(),
                    requires: Vec::new(),
                    ensures: Vec::new(),
                    proof_parameters: Vec::new(),
                },
            });
        let mut module = terminal_psi::TerminalModule::declarations();
        let mismatch = program.publish_theorem_parameters(&mut module).unwrap_err();
        assert_eq!(mismatch.reason, ForeignIdentity);

        // An invalid symbol handle on a proof citation reports ForeignIdentity.
        let invalid_citation = crate::source_state::expression::StaticMachineArgument::default();
        let source_refusal = program.theorem_source(id, &invalid_citation).unwrap_err();
        assert_eq!(source_refusal.reason, ForeignIdentity);
        let arg_refusal = program.theorem_argument(id, &invalid_citation).unwrap_err();
        assert_eq!(arg_refusal.reason, ForeignIdentity);
    }

    #[test]
    fn theorem_contract_rejects_operational_forms_as_violation() {
        use crate::source_state::name::Identifier;
        use crate::source_state::signature::{SignatureContract, StateParameter};
        use crate::source_state::types::TypeReferenceNode;
        use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
        use numerics::integer_carrier::FixedInteger;
        use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason::Violation;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            builtin_type_symbols()
                .into_iter()
                .chain([(SymbolKind::Parameter, SymbolNameRef::Static("x"))]),
        );
        let handles: Vec<_> = children.handles().collect();
        let param_x = handles[symbols::BUILTIN_TYPE_COUNT];

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let mut_u32_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: u32_ref,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: None,
            });
        let plain_param = typed.state_parameters.insert_many([StateParameter {
            symbol: param_x,
            name: Identifier::generated("x"),
            type_reference: u32_ref,
            is_const: false,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
        }]);
        let mut_param = typed.state_parameters.insert_many([StateParameter {
            symbol: param_x,
            name: Identifier::generated("x"),
            type_reference: u32_ref,
            is_const: false,
            is_mutable: true,
            relevance: language_core::BindingRelevance::Relevant,
        }]);
        let mut_ref_param = typed.state_parameters.insert_many([StateParameter {
            symbol: param_x,
            name: Identifier::generated("x"),
            type_reference: mut_u32_ref,
            is_const: false,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
        }]);
        let crash_contracts = typed.signature_contracts.insert_many([SignatureContract {
            kind: SignatureContractKind::Crashes {
                cause: crate::source_state::signature::CrashCause::Trap,
                modality: language_core::OperationalModality::May,
            },
            ..Default::default()
        }]);

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);

        let base = StateSignature {
            symbol: root,
            parameters: plain_param,
            termination_guarantee: source_declarations::TerminationGuarantee::Terminates {
                premises: Vec::new(),
            },
            ..Default::default()
        };
        // Positive twin: clean terminating theorem contract with plain scalar input succeeds.
        let (contract, _, _) = program
            .theorem_contract(id, &base)
            .expect("plain terminating theorem contract must succeed");
        assert_eq!(contract.parameters.len(), 1);

        // Negative twins: runtime return type, suspends, blocks, non-termination, mutable
        // parameter, crash clause, and `@mutable` borrow all reject as Violation.
        let cases = [
            StateSignature {
                return_type: u32_ref,
                ..base.clone()
            },
            StateSignature {
                suspends: true,
                ..base.clone()
            },
            StateSignature {
                blocks: true,
                ..base.clone()
            },
            StateSignature {
                termination_guarantee: source_declarations::TerminationGuarantee::NoGuarantee,
                ..base.clone()
            },
            StateSignature {
                parameters: mut_param,
                ..base.clone()
            },
            StateSignature {
                contracts: crash_contracts,
                ..base.clone()
            },
            StateSignature {
                parameters: mut_ref_param,
                ..base
            },
        ];
        for (index, case) in cases.iter().enumerate() {
            let err = program
                .theorem_contract(id, case)
                .err()
                .unwrap_or_else(|| panic!("operational theorem contract case {index} must reject"));
            assert_eq!(err.reason, Violation, "case {index}: {err:?}");
        }
    }

    #[test]
    fn stored_theorem_resolves_nested_member_and_classifies_const_and_cycle_errors() {
        use crate::source_state::callable_values::MachineValue;
        use crate::source_state::constant::ConstDeclaration;
        use crate::source_state::expression::{
            EvidenceProjection, ExpressionNode, MemberSelection, NamePath, StaticMachineArgument,
            TableMemberExpression, TableStructLiteral, TableStructLiteralField,
        };
        use crate::source_state::machine::Machine;
        use crate::source_state::name::Identifier;
        use crate::source_state::state::State;
        use crate::source_state::statement::{StatementNode, TableLocalData};
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason::Violation;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("step_thm")),
                (SymbolKind::State, SymbolNameRef::Static("entry")),
                (SymbolKind::Const, SymbolNameRef::Static("OUTER")),
                (SymbolKind::Machine, SymbolNameRef::Static("caller")),
            ],
        );
        let thm_sym = children.handle_at(0);
        let thm_state = children.handle_at(1);
        let outer_const = children.handle_at(2);
        let caller_sym = children.handle_at(3);
        let caller_state = symbols
            .insert_children(
                caller_sym,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .handle_at(0);
        let caller_locals = symbols.insert_children(
            caller_state,
            [
                (SymbolKind::Local, SymbolNameRef::Static("inner_local")),
                (SymbolKind::Local, SymbolNameRef::Static("cycle_local")),
            ],
        );
        let inner_local = caller_locals.handle_at(0);
        let cycle_local = caller_locals.handle_at(1);

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let thm_states = typed.machine_states.insert_many([State {
            symbol: thm_state,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: thm_sym,
            is_public: true,
            states: thm_states,
            body_is_present: true,
            ..Default::default()
        });

        let step_val = typed
            .expression_table
            .insert(ExpressionNode::MachineValue(Box::new(MachineValue {
                selected: StaticMachineArgument {
                    symbol: thm_sym,
                    ..Default::default()
                },
                ..Default::default()
            })));
        let inner_fields = typed
            .expression_table
            .insert_struct_fields([TableStructLiteralField {
                name: Identifier::generated("step"),
                value: step_val,
                ..Default::default()
            }]);
        let inner_lit =
            typed
                .expression_table
                .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                    fields: inner_fields,
                    ..Default::default()
                }));
        let outer_fields = typed
            .expression_table
            .insert_struct_fields([TableStructLiteralField {
                name: Identifier::generated("inner"),
                value: inner_lit,
                ..Default::default()
            }]);
        let outer_lit =
            typed
                .expression_table
                .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                    fields: outer_fields,
                    ..Default::default()
                }));
        typed.tables.const_declarations.append_to_span(
            &mut typed.roots.const_declarations,
            ConstDeclaration {
                symbol: outer_const,
                evaluated_value: Some(numeric_literals::EvaluatedConstant::Encoded(
                    "record".to_owned(),
                )),
                materialized_initializer: outer_lit,
                ..Default::default()
            },
        );

        let outer_ref_expr = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("OUTER")],
            outer_const,
            outer_const,
        ));
        let outer_inner_expr =
            typed
                .expression_table
                .insert(ExpressionNode::Member(TableMemberExpression {
                    receiver: outer_ref_expr,
                    selection: MemberSelection::Field(symbols::SymbolHandle::invalid()),
                    member: Identifier::generated("inner"),
                    case_variant: None,
                }));
        let cycle_ref_expr = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("cycle_local")],
            cycle_local,
            cycle_local,
        ));
        let caller_stmts = typed.statement_table.insert_statements([
            StatementNode::LocalData(TableLocalData {
                role: language_core::LocalBindingRole::Value,
                symbol: inner_local,
                name: Identifier::generated("inner_local"),
                initial_value: outer_inner_expr,
                is_mutable: false,
                ..Default::default()
            }),
            StatementNode::LocalData(TableLocalData {
                role: language_core::LocalBindingRole::Value,
                symbol: cycle_local,
                name: Identifier::generated("cycle_local"),
                initial_value: cycle_ref_expr,
                is_mutable: false,
                ..Default::default()
            }),
        ]);
        let caller_states = typed.machine_states.insert_many([State {
            symbol: caller_state,
            statement_nodes: caller_stmts,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: caller_sym,
            states: caller_states,
            body_is_present: true,
            ..Default::default()
        });

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);

        // Positive twin: `inner_local.step` where `inner_local = OUTER.inner` resolves cleanly.
        let nested_arg = StaticMachineArgument {
            evidence_projection: Some(EvidenceProjection {
                term: Identifier::generated("inner_local"),
                member: Identifier::generated("step"),
                term_symbol: inner_local,
            }),
            ..Default::default()
        };
        let resolved = program
            .theorem_source(id, &nested_arg)
            .expect("nested constant member projection in stored_theorem must resolve");
        assert!(matches!(resolved, terminal_psi::TheoremSource::Named(_)));

        // Negative twin 1: cyclic immutable local initializer -> ForeignIdentity.
        let cycle_arg = StaticMachineArgument {
            evidence_projection: Some(EvidenceProjection {
                term: Identifier::generated("cycle_local"),
                member: Identifier::generated("step"),
                term_symbol: cycle_local,
            }),
            ..Default::default()
        };
        let cycle_err = program
            .theorem_source(id, &cycle_arg)
            .expect_err("cyclic stored theorem local must refuse as ForeignIdentity");
        assert_eq!(cycle_err.reason, ForeignIdentity);

        // Negative twin 2: constant literal in theorem_source -> Violation.
        let const_lit_arg = StaticMachineArgument {
            symbol: thm_sym,
            const_literal: Some(numeric_literals::IntegerLiteral::from_value(7)),
            ..Default::default()
        };
        let lit_err = program
            .theorem_source(id, &const_lit_arg)
            .expect_err("const literal cannot supply a theorem argument");
        assert_eq!(lit_err.reason, Violation);

        // Negative twin 3: incomplete retained static application -> ForeignIdentity.
        let half_app = StaticMachineArgument {
            symbol: thm_sym,
            authored_machine_application:
                crate::source_state::static_applications::StaticMachineApplicationHandle::from_parts(
                    1, 1,
                ),
            ..Default::default()
        };
        let half_err = program
            .theorem_source(id, &half_app)
            .expect_err("incomplete retained static application must refuse as ForeignIdentity");
        assert_eq!(half_err.reason, ForeignIdentity);
    }

    #[test]
    fn evidence_field_citation_binds_record_slots_and_proposition_premises() {
        use crate::source_state::data::{DataDefinition, DataField, DataMember};
        use crate::source_state::expression::{
            BinaryOperator, ExpressionNode, MemberSelection, NamePath, TableBinaryExpression,
            TableMemberExpression,
        };
        use crate::source_state::machine::Machine;
        use crate::source_state::mathematical::{
            MathematicalBody, MathematicalDefinition, MathematicalParameter, MathematicalType,
        };
        use crate::source_state::name::Identifier;
        use crate::source_state::state::State;
        use crate::source_state::types::TypeReferenceNode;
        use crate::source_symbols::{
            SymbolTableBuilder, builtin_function_symbols, builtin_type_symbols,
            fixed_core_declaration_symbols,
        };
        use numerics::integer_carrier::FixedInteger;
        use symbols::{
            BuiltinFunction, BuiltinTypeAtom, FixedCoreDeclaration, SymbolKind, SymbolNameRef,
        };

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            builtin_type_symbols()
                .into_iter()
                .chain(builtin_function_symbols())
                .chain(fixed_core_declaration_symbols())
                .chain([
                    (SymbolKind::Data, SymbolNameRef::Static("Pair")),
                    (SymbolKind::Field, SymbolNameRef::Static("x")),
                    (SymbolKind::Field, SymbolNameRef::Static("y")),
                    (SymbolKind::Machine, SymbolNameRef::Static("sym_thm")),
                    (SymbolKind::State, SymbolNameRef::Static("entry")),
                    (
                        SymbolKind::MathematicalDefinition,
                        SymbolNameRef::Static("same"),
                    ),
                    (SymbolKind::Parameter, SymbolNameRef::Static("a")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("b")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("p")),
                ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let base =
            symbols::BUILTIN_TYPE_COUNT + BuiltinFunction::COUNT + FixedCoreDeclaration::COUNT;
        let pair_sym = handles[base];
        let pair_x = handles[base + 1];
        let pair_y = handles[base + 2];
        let thm_sym = handles[base + 3];
        let thm_state = handles[base + 4];
        let same_sym = handles[base + 5];
        let param_a = handles[base + 6];
        let param_b = handles[base + 7];
        let binder_p = handles[base + 8];

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let pair_members = typed.data_members.insert_many([
            DataMember::Field(DataField {
                symbol: pair_x,
                name: Identifier::generated("x"),
                type_reference: u32_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            }),
            DataMember::Field(DataField {
                symbol: pair_y,
                name: Identifier::generated("y"),
                type_reference: u32_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            }),
        ]);
        typed.push_data_definition(DataDefinition {
            symbol: pair_sym,
            name: Identifier::generated("Pair"),
            members: pair_members,
            ..Default::default()
        });
        let pair_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: pair_sym,
            name: Identifier::generated("Pair"),
        });
        let thm_states = typed.machine_states.insert_many([State {
            symbol: thm_state,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: thm_sym,
            is_public: true,
            states: thm_states,
            body_is_present: true,
            ..Default::default()
        });

        let u32_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(u32_ref));
        let pair_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(pair_ref));
        let same_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: same_sym,
            name: Identifier::generated("same"),
        });
        let same_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(same_ref));
        let a_expr = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("a")],
            param_a,
            param_a,
        ));
        let b_expr = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("b")],
            param_b,
            param_b,
        ));
        let same_body =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Equal,
                    left: a_expr,
                    right: b_expr,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let same_params = typed.mathematical_parameters.insert_many([
            MathematicalParameter {
                symbol: param_a,
                name: Identifier::generated("a"),
                relevance: language_core::BindingRelevance::Relevant,
                ty: u32_math,
            },
            MathematicalParameter {
                symbol: param_b,
                name: Identifier::generated("b"),
                relevance: language_core::BindingRelevance::Relevant,
                ty: u32_math,
            },
        ]);
        let zero = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(0),
        ));
        let zero_type = typed
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(zero));
        let zero_args = typed
            .type_reference_table
            .insert_type_reference_handles([zero_type]);
        let strict_symbol = typed
            .symbols
            .fixed_core_declaration_symbol(FixedCoreDeclaration::Strict)
            .unwrap();
        let strict_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: strict_symbol,
                base_name: Identifier::generated("core::Strict"),
                lifetime_arguments: Vec::new(),
                arguments: zero_args,
            });
        let strict_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(strict_ref));
        typed.push_mathematical_definition(MathematicalDefinition {
            symbol: same_sym,
            name: Identifier::generated("same"),
            parameters: same_params,
            result: strict_math,
            body: MathematicalBody::Definition(same_body),
            ..Default::default()
        });

        let p_expr1 = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("p")],
            binder_p,
            binder_p,
        ));
        let p_expr2 = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("p")],
            binder_p,
            binder_p,
        ));
        let p_x = typed
            .expression_table
            .insert(ExpressionNode::Member(TableMemberExpression {
                receiver: p_expr1,
                selection: MemberSelection::Field(pair_x),
                member: Identifier::generated("x"),
                case_variant: None,
            }));
        let p_y = typed
            .expression_table
            .insert(ExpressionNode::Member(TableMemberExpression {
                receiver: p_expr2,
                selection: MemberSelection::Field(pair_y),
                member: Identifier::generated("y"),
                case_variant: None,
            }));
        let prem_args = typed.expression_table.insert_expression_handles([p_x, p_y]);
        let concl_args = typed.expression_table.insert_expression_handles([p_y, p_x]);
        let premise_ty = typed
            .mathematical_types
            .insert(MathematicalType::Application {
                callee: same_math,
                arguments: prem_args,
            });
        let concl_ty = typed
            .mathematical_types
            .insert(MathematicalType::Application {
                callee: same_math,
                arguments: concl_args,
            });
        let imp_ty = typed.mathematical_types.insert(MathematicalType::Arrow {
            binder: None,
            domain: premise_ty,
            codomain: concl_ty,
        });
        let full_ty = typed.mathematical_types.insert(MathematicalType::Arrow {
            binder: Some(binder_p),
            domain: pair_math,
            codomain: imp_ty,
        });
        let init_expr = typed.expression_table.insert_name_path(&NamePath::resolved(
            vec![Identifier::generated("sym_thm")],
            thm_sym,
            thm_sym,
        ));

        // Negative twin: higher-order arrow domain `(u32 -> u32) -> same(p.y, p.x)` stays Unsupported.
        let ho_domain = typed.mathematical_types.insert(MathematicalType::Arrow {
            binder: None,
            domain: u32_math,
            codomain: u32_math,
        });
        let ho_ty = typed.mathematical_types.insert(MathematicalType::Arrow {
            binder: None,
            domain: ho_domain,
            codomain: concl_ty,
        });

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);

        // Positive twin: `(p: Pair) -> same(p.x, p.y) -> same(p.y, p.x)` flattens Pair's two
        // scalar fields and records both the premise (`requires`) and conclusion (`ensures`).
        program
            .read_evidence_field_citation(id, "sym", full_ty, init_expr, &[])
            .expect("record binder and proposition premise arrow must lower cleanly");
        assert_eq!(program.evidence_field_citations.len(), 1);
        let citation = &program.evidence_field_citations[0];
        assert_eq!(citation.expected.parameters.len(), 2);
        assert_eq!(citation.expected.requires.len(), 1);
        assert_eq!(citation.expected.ensures.len(), 1);

        // Negative twin: higher-order arrow domain refuses as Unsupported.
        let ho_err = program
            .read_evidence_field_citation(id, "bad_ho", ho_ty, init_expr, &[])
            .expect_err("higher-order arrow domain must stay Unsupported");
        assert_eq!(
            ho_err.reason,
            terminal_check_tables::RefusalReason::Unsupported
        );
    }

    #[test]
    fn stored_theorem_and_default_contract_reject_violations() {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_symbols::SymbolTableBuilder;
        use numeric_literals::IntegerLiteral;
        use symbols::{SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason::Violation;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let param_sym = symbols
            .insert_children(root, [(SymbolKind::Parameter, SymbolNameRef::Static("p"))])
            .handles()
            .next()
            .unwrap();

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let int_expr = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(7)));

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);

        // Default state on a logical theorem contract -> Violation.
        let default_sig = StateSignature {
            is_default: true,
            termination_guarantee: source_declarations::TerminationGuarantee::Terminates {
                premises: Vec::new(),
            },
            ..Default::default()
        };
        let default_err = program.theorem_contract(id, &default_sig).unwrap_err();
        assert_eq!(default_err.reason, Violation);
        assert!(default_err.detail.contains("default state"));

        // Stored theorem citation on a parameter (not a constant or immutable local) -> Violation.
        let mut visited = Vec::new();
        let param_err = program
            .resolve_stored_record_symbol(id, param_sym, &mut visited)
            .unwrap_err();
        assert_eq!(param_err.reason, Violation);
        assert!(
            param_err
                .detail
                .contains("other than a constant or an immutable local")
        );

        // Stored theorem citation whose initializer is not a record literal -> Violation.
        let expr_err = program
            .resolve_stored_record_expr(id, int_expr, &mut visited)
            .unwrap_err();
        assert_eq!(expr_err.reason, Violation);
        assert!(expr_err.detail.contains("names no one record"));
    }
}
