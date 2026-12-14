//! Retained generic applications share one complete binder tuple, regardless
//! of whether the declaration combines types, value consts or schema consts.
#![deny(clippy::wildcard_enum_match_arm)]

use crate::body::ValueType;
use crate::publication::identity as foreign;
use crate::read::Program;
use crate::source_state::trait_definition::AppliedTraitScope;
use semantic_vocabulary::{MachineId, ScalarTerm};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

/// Rigid values in a generic call are drawn from the enclosing declaration.
#[derive(Debug)]
pub(in crate::read) enum ValueArgument {
    Scalar(ScalarTerm),
    Structural {
        formal: SymbolHandle,
        carrier: ValueType,
    },
    StructuralCase {
        case: usize,
        carrier: ValueType,
    },
    StructuralExpression {
        expression: crate::source_state::expression::ExpressionHandle,
        carrier: ValueType,
    },
}

#[derive(Debug)]
pub(in crate::read) struct ApplicationArguments<'source> {
    /// Original source scope for callbacks nested in this application.
    pub(in crate::read) lexical_owner: SymbolHandle,
    pub(in crate::read) types: Vec<ValueType>,
    pub(in crate::read) type_sources: Vec<(
        SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )>,
    pub(in crate::read) values: Vec<ValueArgument>,
    pub(in crate::read) proofs: Vec<crate::body::ProofSupply>,
    pub(in crate::read) const_sources: Vec<(
        SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )>,
    pub(in crate::read) callables: Vec<(
        SymbolHandle,
        &'source crate::source_state::expression::StaticMachineArgument,
    )>,
    pub(in crate::read) records: Vec<(
        SymbolHandle,
        SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )>,
    /// The callee's lifetimes its record actuals fix, as (callee, caller)
    /// regions. The call's runtime arguments must agree with them.
    pub(in crate::read) lifetimes: Vec<(
        crate::source_state::type_identity::LifetimeParameterIdentity,
        crate::source_state::type_identity::LifetimeParameterIdentity,
    )>,
}

pub(in crate::read) struct RetainedBindings<'source> {
    entries: Vec<(
        (u32, u32),
        &'source crate::source_state::static_applications::StaticMachineBinding,
    )>,
}

impl<'source> RetainedBindings<'source> {
    fn key(symbol: SymbolHandle) -> (u32, u32) {
        (symbol.arena_index(), symbol.generation())
    }

    pub(in crate::read) fn get(
        &self,
        symbol: &SymbolHandle,
    ) -> Option<&&'source crate::source_state::static_applications::StaticMachineBinding> {
        let key = Self::key(*symbol);
        self.entries
            .binary_search_by_key(&key, |(existing, _)| *existing)
            .ok()
            .map(|index| &self.entries[index].1)
    }

    pub(in crate::read) fn contains_key(&self, symbol: &SymbolHandle) -> bool {
        let key = Self::key(*symbol);
        self.entries
            .binary_search_by_key(&key, |(existing, _)| *existing)
            .is_ok()
    }

    fn insert(
        &mut self,
        symbol: SymbolHandle,
        binding: &'source crate::source_state::static_applications::StaticMachineBinding,
    ) -> Option<&'source crate::source_state::static_applications::StaticMachineBinding> {
        let key = Self::key(symbol);
        match self.entries.last_mut() {
            None => {
                self.entries.push((key, binding));
                None
            }
            Some((last_key, _)) if key > *last_key => {
                self.entries.push((key, binding));
                None
            }
            Some((last_key, last_binding)) if key == *last_key => {
                Some(std::mem::replace(last_binding, binding))
            }
            Some(_) => match self
                .entries
                .binary_search_by_key(&key, |(existing, _)| *existing)
            {
                Ok(index) => Some(std::mem::replace(&mut self.entries[index].1, binding)),
                Err(index) => {
                    self.entries.insert(index, (key, binding));
                    None
                }
            },
        }
    }
}

/// Source-only authentication is shared with static partition discovery,
/// which runs before any checking machine or scalar input is allocated.
pub(in crate::read) struct ApplicationBindings<'source> {
    lexical_owner: SymbolHandle,
    pub(in crate::read) parameters:
        arena::RootRows<'source, crate::source_state::data::TypeParameter>,
    pub(in crate::read) inherited: bool,
    pub(in crate::read) bindings: RetainedBindings<'source>,
}

fn caller_origin(
    typed: &crate::source_state::TypedTrees,
    caller: SymbolHandle,
) -> crate::SourceOrigin {
    typed
        .symbols
        .symbol_provenance_source_span(caller)
        .or_else(|| typed.symbols.symbol_source_span(caller))
        .map_or(
            crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            crate::SourceOrigin::of,
        )
}

impl<'source> Program<'source> {
    pub(in crate::read) fn application_bindings(
        &self,
        id: MachineId,
        caller: SymbolHandle,
        target: SymbolHandle,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        authored: &[crate::source_state::expression::StaticMachineArgument],
    ) -> Checked<ApplicationBindings<'source>> {
        let typed = self.typed;
        let parameters = if let Some(machine) = typed.machine_by_symbol(target) {
            typed.machine_type_parameters(machine)
        } else if let Some((_, method)) = typed.trait_machine_signature(target) {
            typed.state_signature_type_parameters(method)
        } else {
            return Err(foreign(id, "generic application has no actual callee"));
        };
        let source = if application.is_valid() {
            if !typed
                .expression_table
                .static_machine_application_is_valid(application)
            {
                return Err(foreign(
                    id,
                    "generic application has a stale retained source",
                ));
            }
            let source = typed
                .expression_table
                .static_machine_application(application);
            if !typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(source.lexical_owner)
                || (source.lexical_owner != caller
                    && typed
                        .machine_by_own_or_state_symbol(source.lexical_owner)
                        .is_none_or(|machine| machine.symbol != caller))
                || (source.registration_operation != target
                    && typed
                        .machine_by_own_or_state_symbol(source.registration_operation)
                        .map(|machine| machine.symbol)
                        != Some(target))
            {
                return Err(foreign(
                    id,
                    "generic application has another source owner or declaration",
                ));
            }
            if !source.selected_machine_arguments.is_empty()
                || !source.input_selections.is_empty()
                || !source.lifetime_bindings.is_empty()
                || source.conformance_selection.is_some()
                || source.callable_contract_source.is_valid()
            {
                return Err(crate::read::unavailable(
                    id,
                    "generic application has another static feature",
                ));
            }
            Some(source)
        } else {
            None
        };
        let arguments = source.map_or(&[][..], |_| {
            typed
                .expression_table
                .static_machine_application_arguments(application)
        });
        let bindings = source.map_or(&[][..], |_| {
            typed
                .expression_table
                .static_machine_application_bindings(application)
        });
        if source.is_some_and(|source| {
            arguments.len() != source.arguments.len() || bindings.len() != source.bindings.len()
        }) {
            return Err(foreign(
                id,
                "generic application has a stale argument or binding span",
            ));
        }
        if !authored.is_empty() && authored != arguments {
            return Err(foreign(
                id,
                "generic actuals differ from their retained source tuple",
            ));
        }
        let inherited = bindings.is_empty()
            && parameters.iter().all(|parameter| {
                typed.symbols.symbols().nodes().is_valid(parameter.symbol)
                    && typed.symbols.get(parameter.symbol).parent != target
                    && typed
                        .declaration_type_parameters(caller)
                        .iter()
                        .any(|actual| actual == parameter)
            })
            && match source {
                // Named transitions have no separate static application. Their
                // inherited binders are the same original caller inputs.
                None => arguments.is_empty(),
                Some(source) => {
                    // Source preparation retains captured arguments before it
                    // can prepare bindings. Each capture must still name this
                    // exact original binder in its original position.
                    source.binding_declaration == target
                        && arguments.len() == parameters.len()
                        && parameters
                            .iter()
                            .zip(arguments)
                            .all(|(parameter, argument)| {
                                argument.symbol == parameter.symbol
                                    && argument.application.is_none()
                                    && argument.evidence_projection.is_none()
                                    && argument.const_literal.is_none()
                                    && (!argument.type_reference.is_valid()
                                        || typed
                                            .static_operand_from_type_reference(
                                                argument.type_reference,
                                            )
                                            .is_ok_and(|retained| {
                                                retained.symbol == parameter.symbol
                                                    && retained.application.is_none()
                                                    && retained.evidence_projection.is_none()
                                                    && retained.const_literal.is_none()
                                            }))
                                    && typed
                                        .static_operand_region_supplier(
                                            argument,
                                            source.lexical_owner,
                                        )
                                        .is_ok()
                            })
                }
            };
        if !inherited
            && (source.is_none_or(|source| source.binding_declaration != target)
                || arguments.len() != parameters.len()
                || bindings.len() != parameters.len())
        {
            return Err(foreign(
                id,
                "generic application has no complete exact binder tuple",
            ));
        }
        let mut retained = RetainedBindings {
            entries: Vec::with_capacity(bindings.len()),
        };
        for binding in bindings {
            if !typed.symbols.symbols().nodes().is_valid(binding.parameter) {
                return Err(foreign(
                    id,
                    "generic application has a foreign retained binder",
                ));
            }
            if retained.insert(binding.parameter, binding).is_some() {
                return Err(foreign(id, "generic application repeats a retained binder"));
            }
        }
        if !inherited
            && parameters
                .iter()
                .any(|parameter| !retained.contains_key(&parameter.symbol))
        {
            return Err(foreign(id, "generic application lost a declared binder"));
        }
        Ok(ApplicationBindings {
            lexical_owner: source.map_or(caller, |source| source.lexical_owner),
            parameters,
            inherited,
            bindings: retained,
        })
    }

    fn application_value(
        &mut self,
        id: MachineId,
        caller: SymbolHandle,
        parameter: SymbolHandle,
        type_reference: crate::source_state::types::TypeReferenceHandle,
        reference: Option<crate::source_state::types::TypeReferenceHandle>,
    ) -> Checked<ValueArgument> {
        let typed = self.typed;
        let carrier = self.value_type(id, type_reference)?;
        let Some(scalar_type) = carrier.scalar() else {
            if let Some(reference) = reference
                && crate::source_state::canonical_const_carrier_is_supported(typed, type_reference)
                && let Some(canonical) =
                    crate::source_state::canonical_const_argument_value(typed, reference)
                && let Some(
                    application_identity::const_value::DecodedCanonicalConstValue::Variant {
                        case_name,
                        fields,
                        ..
                    },
                ) = canonical.decode_encoding()
                && fields.is_empty()
                && let ValueType::Record(record, _, _) = carrier
                && let Some(row) = self.records.get(record)
                && let crate::StorageShape::Sum(cases) = &row.shape
                && let Some(case) = cases.iter().position(|declared| {
                    declared.identity == case_name && declared.fields.is_empty()
                })
            {
                return Ok(ValueArgument::StructuralCase { case, carrier });
            }
            if let Some(reference) = reference
                && crate::source_state::canonical_const_carrier_is_supported(typed, type_reference)
                && let crate::source_state::types::TypeReferenceNode::ConstExpression(expression) =
                    typed.type_reference_table.type_reference(reference)
                && expression.is_valid()
            {
                return Ok(ValueArgument::StructuralExpression {
                    expression: *expression,
                    carrier,
                });
            }
            let formal = match reference {
                None => parameter,
                Some(reference) => typed
                    .type_reference_table
                    .type_reference(reference)
                    .as_named_symbol()
                    .ok_or_else(|| {
                        crate::read::unavailable(
                            id,
                            "structural static argument has no supplying formal",
                        )
                    })?,
            };
            let supplied = typed
                .declaration_type_parameters(caller)
                .iter()
                .find(|actual| actual.symbol == formal)
                .and_then(|actual| match actual.kind {
                    crate::source_state::data::TypeParameterKind::Const { type_reference }
                    | crate::source_state::data::TypeParameterKind::Value { type_reference } => {
                        Some(type_reference)
                    }
                    crate::source_state::data::TypeParameterKind::Type
                    | crate::source_state::data::TypeParameterKind::Implementation
                    | crate::source_state::data::TypeParameterKind::Proof { .. }
                    | crate::source_state::data::TypeParameterKind::Machine { .. }
                    | crate::source_state::data::TypeParameterKind::Proposition { .. } => None,
                })
                .ok_or_else(|| {
                    foreign(
                        id,
                        "structural static argument is outside the caller's telescope",
                    )
                })?;
            if typed.normalized_type_identity(supplied)
                != typed.normalized_type_identity(type_reference)
            {
                return Err(crate::reject(
                    id,
                    caller_origin(typed, caller),
                    "structural static argument has another carrier",
                ));
            }
            if !crate::source_state::canonical_const_carrier_is_supported(typed, type_reference) {
                return Err(crate::read::unavailable(
                    id,
                    "structural static argument uses an unsupported const carrier",
                ));
            }
            return Ok(ValueArgument::Structural { formal, carrier });
        };
        Ok(ValueArgument::Scalar(if let Some(reference) = reference {
            self.bound_scalar_value(id, scalar_type, reference, true)?
        } else {
            let input = self
                .const_scope
                .iter()
                .find(|input| {
                    input.symbol == parameter
                        && input.owner == id
                        && input.scalar_type == scalar_type
                })
                .ok_or_else(|| foreign(id, "inherited scalar Const lost its exact caller input"))?;
            semantic_vocabulary::ScalarTerm::value(input.value, scalar_type)
        }))
    }

    /// Authenticate the whole tuple once, then read each argument by its binder kind.
    /// Types select a checking instance; scalar consts become its explicit inputs.
    /// The checking frame supplies values; the lexical caller authenticates the source tuple.
    pub(in crate::read) fn application_arguments(
        &mut self,
        id: MachineId,
        caller: SymbolHandle,
        target: SymbolHandle,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        authored: &[crate::source_state::expression::StaticMachineArgument],
    ) -> Checked<ApplicationArguments<'source>> {
        let typed = self.typed;
        let prepared = self.application_bindings(id, caller, target, application, authored)?;
        let parameters = prepared.parameters;
        let inherited = prepared.inherited;
        let retained = prepared.bindings;
        let mut types = Vec::new();
        let mut type_sources = Vec::new();
        let mut values = Vec::new();
        let mut const_sources = Vec::new();
        let mut callables = Vec::new();
        let mut lifetimes: Vec<
            crate::source_state::static_applications::StaticMachineLifetimeBinding,
        > = Vec::new();
        let mut records = Vec::new();
        let mut proofs = Vec::new();
        for parameter in parameters {
            if matches!(
                parameter.kind,
                crate::source_state::data::TypeParameterKind::Proof { .. }
            ) {
                if inherited {
                    let formal = self
                        .theorem_parameters
                        .iter()
                        .zip(&self.theorem_parameter_sources)
                        .find(|(formal, source)| {
                            formal.machine == id && source.binder == parameter.symbol
                        })
                        .map(|(formal, _)| formal.proof_position)
                        .ok_or_else(|| {
                            foreign(id, "forwarded theorem has no exact caller formal")
                        })?;
                    proofs.push(crate::body::ProofSupply::plain(
                        terminal_psi::TheoremSource::Formal(formal),
                    ));
                } else {
                    let binding = retained.get(&parameter.symbol).ok_or_else(|| {
                        foreign(id, "proof parameter has no unique explicit actual")
                    })?;
                    let crate::source_state::static_applications::StaticMachineBindingValue::Proof(
                        argument,
                    ) = &binding.value
                    else {
                        return Err(foreign(
                            id,
                            "proof parameter was supplied with an executable or type binding",
                        ));
                    };
                    proofs.push(self.theorem_argument(id, argument)?);
                }
                continue;
            }
            if let crate::source_state::data::TypeParameterKind::Machine { contract } =
                &parameter.kind
            {
                if typed.machine_parameter_contract_view(contract).is_none() {
                    return Err(foreign(
                        id,
                        "generic callable lost its complete declared contract",
                    ));
                }
                if !inherited {
                    let binding = retained.get(&parameter.symbol).ok_or_else(|| {
                        foreign(id, "callable parameter has no unique retained actual")
                    })?;
                    let crate::source_state::static_applications::StaticMachineBindingValue::Machine(
                        argument,
                    ) = &binding.value
                    else {
                        return Err(foreign(
                            id,
                            "callable parameter was supplied with another binding kind",
                        ));
                    };
                    callables.push((parameter.symbol, argument));
                }
                continue;
            }
            if parameter.kind == crate::source_state::data::TypeParameterKind::Type {
                let value = if inherited {
                    self.scope
                        .iter()
                        .find_map(|(binder, value)| (*binder == parameter.symbol).then_some(*value))
                        .ok_or_else(|| {
                            foreign(id, "inherited type lost its exact caller binding")
                        })?
                } else {
                    let binding = retained.get(&parameter.symbol).ok_or_else(|| {
                        foreign(id, "type parameter has no unique retained actual")
                    })?;
                    let crate::source_state::static_applications::StaticMachineBindingValue::Type(
                        reference,
                    ) = binding.value
                    else {
                        return Err(foreign(
                            id,
                            "type parameter was supplied with another binding kind",
                        ));
                    };
                    type_sources.push((parameter.symbol, reference));
                    self.value_type(id, reference)?
                };
                types.push(value);
                continue;
            }
            let (crate::source_state::data::TypeParameterKind::Const { type_reference }
            | crate::source_state::data::TypeParameterKind::Value { type_reference }) =
                parameter.kind
            else {
                return Err(foreign(
                    id,
                    "generic application changed its declared binder kind",
                ));
            };
            let reference = if inherited {
                None
            } else {
                let binding = retained
                    .get(&parameter.symbol)
                    .ok_or_else(|| foreign(id, "Const parameter has no unique retained actual"))?;
                let crate::source_state::static_applications::StaticMachineBindingValue::Const(
                    reference,
                ) = binding.value
                else {
                    return Err(foreign(
                        id,
                        "Const parameter was supplied with another binding kind",
                    ));
                };
                if !typed
                    .type_reference_table
                    .contains_type_reference(reference)
                {
                    return Err(foreign(id, "Const actual has a stale value reference"));
                }
                Some(reference)
            };
            if !inherited {
                self.prepare_record_parameter(id, target, parameter)?;
            }
            if let Some(record) = self.record_parameter(parameter.symbol) {
                if inherited {
                    continue;
                } // The exact same source value, already formed above.
                let expected_application = record.account.application.clone();
                let actual_ref =
                    reference.ok_or_else(|| foreign(id, "record actual lost its reference"))?;
                let operand = typed
                    .static_operand_from_type_reference(actual_ref)
                    .map_err(|reason| foreign(id, reason))?;
                let (actual, actual_scope) =
                    if let Some(binding) = self.record_parameter(operand.symbol) {
                        if !typed
                            .declaration_type_parameters(caller)
                            .iter()
                            .any(|parameter| parameter.symbol == operand.symbol)
                        {
                            return Err(foreign(
                                id,
                                "forwarded record is outside the caller's exact telescope",
                            ));
                        }
                        let scope = typed
                            .static_record_parameter_schema(caller, operand.symbol)
                            .ok()
                            .flatten();
                        (binding.account.application.clone(), scope)
                    } else {
                        let scope = AppliedTraitScope::from_conformance_type_reference(
                            typed, actual_ref, caller,
                        );
                        if scope.is_none() {
                            return Err(crate::read::unavailable(
                                id,
                                "record actual has no represented complete schema construction",
                            ));
                        }
                        let identity = scope
                            .as_ref()
                            .and_then(|scope| scope.portable_application_identity(typed))
                            .and_then(|identity| typed.type_identity_text(identity))
                            .ok_or_else(|| {
                                foreign(id, "record actual lost its exact schema application")
                            })?;
                        (identity, scope)
                    };
                if actual != expected_application {
                    // The callee's binder may name the callee's own lifetimes
                    // (`observe<'value, const Encode: TryFrom<Request<@'value
                    // Pair>, ...>>`). Typing bound them from the record actuals
                    // when the call wrote none; bind them the same way here.
                    let written_lifetimes = typed
                        .expression_table
                        .static_machine_application_lifetimes(application);
                    if written_lifetimes.is_empty()
                        && let (Some(raw_required), Some(actual)) = (
                            typed.static_record_schema(type_reference, target),
                            actual_scope.as_ref(),
                        )
                    {
                        let inferred =
                            typed_trees::static_operand_binding::infer_owner_lifetime_bindings(
                                typed,
                                target,
                                caller,
                                &raw_required,
                                actual,
                            )
                            .ok_or_else(|| {
                                crate::reject(
                                    id,
                                    caller_origin(typed, caller),
                                    "record actual has another exact schema application",
                                )
                            })?;
                        for binding in inferred {
                            match lifetimes
                                .iter()
                                .find(|known: &&crate::source_state::static_applications::StaticMachineLifetimeBinding| {
                                    known.parameter == binding.parameter
                                }) {
                                Some(known) if known.argument != binding.argument => {
                                    return Err(crate::reject(
                                        id,
                                        caller_origin(typed, caller),
                                        "record actuals bind one lifetime to different regions",
                                    ));
                                }
                                Some(_) => {}
                                None => lifetimes.push(binding),
                            }
                        }
                    } else if lifetimes.is_empty() {
                        lifetimes.extend(written_lifetimes.iter().cloned());
                    }
                    let required_scope = typed
                        .static_record_schema(type_reference, target)
                        .and_then(|scope| {
                            if type_sources.is_empty()
                                && const_sources.is_empty()
                                && records.is_empty()
                                && lifetimes.is_empty()
                            {
                                Some(scope)
                            } else {
                                // An earlier record actual stands for its
                                // binder in this record's application too.
                                let mut substitutions = Vec::with_capacity(
                                    type_sources.len() + const_sources.len() + records.len(),
                                );
                                substitutions.extend_from_slice(&type_sources);
                                substitutions.extend_from_slice(&const_sources);
                                substitutions.extend(
                                    records
                                        .iter()
                                        .map(|(parameter, _, actual)| (*parameter, *actual)),
                                );
                                scope.under_invocation(
                                    typed,
                                    target,
                                    caller,
                                    &substitutions,
                                    &lifetimes,
                                )
                            }
                        });
                    let Some((required, actual)) = required_scope.zip(actual_scope) else {
                        return Err(foreign(
                            id,
                            "record actual lost its exact schema application",
                        ));
                    };
                    let actual = actual
                        .declaring_scope(typed, required.declaration.symbol)
                        .unwrap_or(actual);
                    let admitted = if required.same_application(typed, &actual) {
                        true
                    } else if let Some(diffs) =
                        required.same_family_index_differences(typed, &actual)
                    {
                        let expected_scope =
                            std::sync::Arc::new(crate::source_state::SourceTypeScope {
                                parent: Some(self.source_scope.clone()),
                                substitutions: required.substitutions.clone(),
                                rigid_parameters: Vec::new(),
                            });
                        let actual_scope =
                            std::sync::Arc::new(crate::source_state::SourceTypeScope {
                                parent: Some(self.source_scope.clone()),
                                substitutions: actual.substitutions.clone(),
                                rigid_parameters: Vec::new(),
                            });
                        self.admit_same_family_trait_differences(
                            id,
                            &diffs,
                            &expected_scope,
                            &actual_scope,
                            caller_origin(typed, caller),
                        )
                    } else {
                        false
                    };
                    if !admitted {
                        return Err(crate::reject(
                            id,
                            caller_origin(typed, caller),
                            "record actual has another exact schema application",
                        ));
                    }
                }
                records.push((parameter.symbol, operand.symbol, actual_ref));
            } else {
                let type_reference = if let Some(reference) = reference {
                    let carrier = typed_trees::static_operand_binding::applied_array_carrier(
                        typed,
                        type_reference,
                        reference,
                        type_sources.iter().chain(&const_sources).copied(),
                    )
                    .map_err(|reason| foreign(id, reason))?;
                    const_sources.push((parameter.symbol, reference));
                    carrier
                } else {
                    type_reference
                };
                values.push(self.application_value(
                    id,
                    caller,
                    parameter.symbol,
                    type_reference,
                    reference,
                )?);
            }
        }
        Ok(ApplicationArguments {
            lexical_owner: prepared.lexical_owner,
            types,
            type_sources,
            values,
            proofs,
            const_sources,
            callables,
            records,
            lifetimes: lifetimes
                .iter()
                .map(|binding| {
                    let identity = |owner, name: &str| {
                        crate::source_state::type_identity::lifetime_parameter_identity(
                            typed, owner, name,
                        )
                    };
                    identity(target, binding.parameter.as_str())
                        .zip(identity(caller, binding.argument.as_str()))
                        .ok_or_else(|| foreign(id, "record actual names an undeclared lifetime"))
                })
                .collect::<Checked<_>>()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::static_applications::StaticMachineApplicationHandle;
    use terminal_check_tables::RefusalReason;

    #[test]
    fn missing_callee_refuses_as_foreign_identity() {
        let typed = TypedTrees::default();
        let program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("nonzero machine id");

        let refused = program
            .application_bindings(
                id,
                SymbolHandle::invalid(),
                SymbolHandle::invalid(),
                StaticMachineApplicationHandle::invalid(),
                &[],
            )
            .err()
            .expect("missing generic callee must refuse as ForeignIdentity");
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
        assert_eq!(refused.detail, "generic application has no actual callee");
    }

    #[test]
    fn structural_static_argument_accepts_same_carrier_and_rejects_mismatch_as_violation() {
        use crate::source_state::data::{
            DataDefinition, DataMember, DataProperties, DataVariant, TypeParameter,
            TypeParameterKind,
        };
        use crate::source_state::machine::Machine;
        use crate::source_state::name::Identifier;
        use crate::source_state::types::TypeReferenceNode;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = symbols.insert_children(
            root,
            [
                (SymbolKind::Data, SymbolNameRef::Static("TagA")),
                (SymbolKind::Data, SymbolNameRef::Static("TagB")),
                (SymbolKind::Machine, SymbolNameRef::Static("caller")),
            ],
        );
        let tag_a = decls.handle_at(0);
        let tag_b = decls.handle_at(1);
        let caller = decls.handle_at(2);
        let case_a = symbols
            .insert_children(tag_a, [(SymbolKind::Variant, SymbolNameRef::Static("One"))])
            .handle_at(0);
        let case_b = symbols
            .insert_children(tag_b, [(SymbolKind::Variant, SymbolNameRef::Static("One"))])
            .handle_at(0);
        let caller_formal = symbols
            .insert_children(
                caller,
                [(SymbolKind::TypeParameter, SymbolNameRef::Static("Tag"))],
            )
            .handle_at(0);

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let tag_a_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: tag_a,
            name: Identifier::generated("TagA"),
        });
        let tag_b_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: tag_b,
            name: Identifier::generated("TagB"),
        });
        let formal_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: caller_formal,
            name: Identifier::generated("Tag"),
        });
        let members_a = typed
            .data_members
            .insert_many([DataMember::Variant(DataVariant {
                symbol: case_a,
                name: Identifier::generated("One"),
                ..Default::default()
            })]);
        let members_b = typed
            .data_members
            .insert_many([DataMember::Variant(DataVariant {
                symbol: case_b,
                name: Identifier::generated("One"),
                ..Default::default()
            })]);
        let copy_props = DataProperties {
            multiplicity: language_core::Multiplicity::Unrestricted,
        };
        typed.push_data_definition(DataDefinition {
            symbol: tag_a,
            name: Identifier::generated("TagA"),
            properties: copy_props,
            members: members_a,
            ..Default::default()
        });
        typed.push_data_definition(DataDefinition {
            symbol: tag_b,
            name: Identifier::generated("TagB"),
            properties: copy_props,
            members: members_b,
            ..Default::default()
        });
        let caller_params = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: caller_formal,
            name: Identifier::generated("Tag"),
            kind: TypeParameterKind::Const {
                type_reference: tag_a_ref,
            },
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: caller,
            name: Identifier::generated("caller"),
            type_parameters: caller_params,
            ..Default::default()
        });

        let id = MachineId::new(1).expect("nonzero machine id");
        let mut program = Program::new(&typed, false);

        // Positive: forwarding a structural const formal whose carrier matches succeeds.
        let matched = program
            .application_value(id, caller, caller_formal, tag_a_ref, Some(formal_ref))
            .expect("matching structural const carrier must succeed");
        assert!(matches!(
            matched,
            ValueArgument::Structural { formal, .. } if formal == caller_formal
        ));

        // Negative: forwarding a structural const formal of TagA for a TagB parameter is a Violation.
        let mismatched = program
            .application_value(id, caller, caller_formal, tag_b_ref, Some(formal_ref))
            .expect_err("mismatched structural const carrier must refuse");
        assert_eq!(mismatched.reason, RefusalReason::Violation);
        assert_eq!(
            mismatched.detail,
            "structural static argument has another carrier"
        );
    }
}
