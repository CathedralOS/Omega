//! An indexed domain must form for arbitrary const inputs, even when every
//! use supplies the same literal. Only concrete applications publish domain
//! predicates, whose sole value parameter in Psi is `self`.
use crate::read::contracts::{ClauseScope, ResultTerm};
use crate::read::{PredicateDefinition, Program};
use crate::source_state::data::TypeParameterKind;
use crate::source_state::domain::{DomainDefinition, ProofFact};
use crate::source_state::references::collect_expression_references;
use semantic_vocabulary::{MachineId, Proposition, ScalarQualificationSetId, ScalarTerm, ValueId};
use terminal_check_tables::Checked;
use terminal_psi::{MathematicalPredicateBody, ValueDeclaration};

impl Program<'_> {
    /// A family whose clauses read a const needs a separate check with that
    /// const in scope. Keep the ordinary domain reader for all other headers.
    fn has_bound_scalar_predicate(&self, id: MachineId, domain: &DomainDefinition) -> bool {
        let typed = self.typed;
        if domain.access_policy.is_some()
            || !domain.content_projections.is_empty()
            || domain.cleanup_selection.is_some()
            || !domain.operators.is_empty()
            || domain.alias.is_some()
            || domain.classification.is_some()
            || domain.semantic_roles != Default::default()
        {
            return false;
        }
        let binders = typed.domain_type_parameters(domain);
        if binders.is_empty() {
            return false;
        }
        let facts = typed.proof_facts.span_or_empty(domain.facts);
        if facts.is_empty() {
            return false;
        }
        if !binders.iter().all(|parameter| {
            matches!(parameter.kind, TypeParameterKind::Const { .. })
                && parameter.bounds == Default::default()
        }) || !crate::source_state::domain::has_direct_index_telescope(typed, domain)
        {
            return false;
        }
        let width_carrier = matches!(
            crate::source_state::domain::carrier_binding(typed, domain),
            Some(crate::source_state::domain::DomainCarrierBinding::IntegerWidth(_))
        );
        if !width_carrier && self.scalar_type(id, domain.target_type).is_err() {
            return false;
        }
        facts
            .iter()
            .all(|fact| matches!(fact, ProofFact::Expression(_) | ProofFact::Membership(_)))
            && (width_carrier
                || facts.iter().any(|fact| {
                    let expression = match fact {
                        ProofFact::Expression(expression) => *expression,
                        ProofFact::Membership(membership) => membership.value,
                        _ => return false,
                    };
                    let reads = collect_expression_references(typed, expression);
                    binders
                        .iter()
                        .any(|binder| reads.symbols.contains(&binder.symbol))
                }))
    }

    /// Integer restrictions let formation use the operations of each admitted
    /// integer family. Otherwise the predicate must form for an arbitrary type.
    pub(crate) fn admitted_domain_carrier_families(
        &self,
        domain: &DomainDefinition,
    ) -> Option<Vec<crate::read::carriers::CarrierFamily>> {
        let typed = self.typed;
        if domain.access_policy.is_some()
            || !domain.content_projections.is_empty()
            || domain.cleanup_selection.is_some()
            || !domain.operators.is_empty()
            || domain.alias.is_some()
            || domain.classification.is_some()
            || domain.semantic_roles != Default::default()
        {
            return None;
        }
        let binders = typed.domain_type_parameters(domain);
        if binders.len() != 1 {
            return None;
        }
        let carrier_binder = &binders[0];
        if carrier_binder.bounds != Default::default() {
            return None;
        }
        let facts = typed.proof_facts.span_or_empty(domain.facts);
        if facts.is_empty() {
            return None;
        }
        if crate::source_state::domain::carrier_binding(typed, domain)
            != Some(crate::source_state::domain::DomainCarrierBinding::GenericType)
            || !crate::source_state::domain::index_parameters(typed, domain).is_empty()
            || !crate::source_state::domain::has_direct_index_telescope(typed, domain)
        {
            return None;
        }
        let mut expressions = Vec::with_capacity(facts.len());
        for fact in facts {
            let ProofFact::Expression(expression) = fact else {
                return None;
            };
            expressions.push(*expression);
        }
        let admitted = self.admitted_carrier_families(carrier_binder.symbol, &expressions);
        if !admitted.is_empty() && admitted.iter().all(|family| family.is_integer()) {
            Some(admitted)
        } else {
            Some(vec![crate::read::carriers::CarrierFamily::Other])
        }
    }

    pub(in crate::read) fn require_domain_predicate_form(
        &mut self,
        id: MachineId,
        domain: &DomainDefinition,
    ) -> bool {
        if self.generic_templates.contains(&domain.symbol) {
            return true;
        }
        if self.has_bound_scalar_predicate(id, domain)
            || self.admitted_domain_carrier_families(domain).is_some()
        {
            self.generic_templates.push(domain.symbol);
            return true;
        }
        false
    }

    pub(crate) fn form_domain_predicate_for_carrier(
        &mut self,
        domain: &DomainDefinition,
        family: crate::read::carriers::CarrierFamily,
    ) -> Checked<(MachineId, crate::body::Body)> {
        use crate::body::{
            Body, Ceiling, CrashCeiling, OperationalCeilings, Signature, Statement, Termination,
            ValueType,
        };
        use crate::source_state::expression::{BinaryOperator, ExpressionNode};

        let first = MachineId::new(1).expect("one is nonzero");
        let typed = self.typed;
        self.served(first, domain.symbol)?;
        let binders = typed.domain_type_parameters(domain);
        if binders.len() != 1 {
            return Err(crate::publication::identity(
                first,
                "carrier-generic domain predicate without its carrier parameter",
            ));
        }
        let carrier_binder = &binders[0];
        let mut slots = Vec::new();
        let id = self.read_row(domain.symbol, |program, id| {
            let mut parameters = Vec::new();
            let mut requires = Vec::new();
            let mut requires_text = Vec::new();
            let mut slot_names = Vec::new();
            let mut value_parameters = 0usize;
            let carrier = match family {
                crate::read::carriers::CarrierFamily::Fixed(sign) => {
                    let width_value = ValueId::new(2).expect("two is nonzero");
                    let width_integer = semantic_vocabulary::IntegerType::width_binder();
                    let width_scalar = semantic_vocabulary::ScalarType::Integer(width_integer);
                    let scalar = semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::parameterized(
                            sign,
                            semantic_vocabulary::WidthParameter {
                                owner: id,
                                value: width_value,
                            },
                        ),
                    );
                    parameters.push(ValueType::plain(scalar));
                    parameters.push(ValueType::plain(width_scalar));
                    slot_names.push(domain.subject_name.as_str().to_owned());
                    slot_names.push("__carrier_width".to_owned());
                    requires.push(semantic_vocabulary::Proposition::LessThan(
                        semantic_vocabulary::ScalarTerm::Integer {
                            value: semantic_vocabulary::IntegerValue::Unsigned(0),
                            scalar_type: width_integer,
                        },
                        semantic_vocabulary::ScalarTerm::value(width_value, width_scalar),
                    ));
                    requires_text.push(crate::ClauseText::default());
                    value_parameters = 1;
                    ValueType::plain(scalar)
                }
                crate::read::carriers::CarrierFamily::Unbounded(sign) => {
                    let scalar = semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::unbounded(sign),
                    );
                    parameters.push(ValueType::plain(scalar));
                    slot_names.push(domain.subject_name.as_str().to_owned());
                    ValueType::plain(scalar)
                }
                crate::read::carriers::CarrierFamily::Other => {
                    program.scope = crate::read::type_parameters::rigid_type_scope(binders);
                    program.generic_binders.push(carrier_binder.symbol);
                    program.source_scope =
                        std::sync::Arc::new(crate::source_state::SourceTypeScope {
                            rigid_parameters: vec![carrier_binder.symbol],
                            ..Default::default()
                        });
                    let carrier = program.value_type(id, domain.target_type)?;
                    parameters.push(carrier);
                    slot_names.push(domain.subject_name.as_str().to_owned());
                    carrier
                }
            };
            slots.extend(parameters.iter().enumerate().map(|(index, &value_type)| {
                crate::read::Slot {
                    symbol: if index == 0 {
                        domain.subject_symbol
                    } else {
                        symbols::SymbolHandle::invalid()
                    },
                    value_type,
                    assignable: false,
                    homed: false,
                    erased: false,
                    borrowed: None,
                    borrowed_regions: crate::body::Regions::NONE,
                }
            }));
            if matches!(family, crate::read::carriers::CarrierFamily::Other) {
                let scope = ClauseScope {
                    slots: &slots,
                    values: &[],
                    bound: &[],
                    owner: domain.symbol,
                    result: ResultTerm::Absent("result in a domain predicate"),
                    subject: None,
                    formal_fields: false,
                    logical: None,
                };
                let clauses =
                    program.with_subject_clause_calls(id, parameters.clone(), |program| {
                        let mut clauses = Vec::new();
                        for fact in typed.proof_facts.span_or_empty(domain.facts) {
                            let (clause, text) = match fact {
                                crate::source_state::domain::ProofFact::Membership(membership) => {
                                    match program
                                        .runtime_membership_clause(id, &scope, membership)
                                        .map_err(|refusal| {
                                            program.read_failure_at(
                                                refusal,
                                                domain.symbol,
                                                "the domain predicate",
                                            )
                                        })? {
                                        Some(pair) => pair,
                                        None => continue,
                                    }
                                }
                                crate::source_state::domain::ProofFact::Proposition(
                                    application,
                                ) => program.named_proposition(id, &scope, application).map_err(
                                    |refusal| {
                                        program.read_failure_at(
                                            refusal,
                                            domain.symbol,
                                            "the domain predicate",
                                        )
                                    },
                                )?,
                                crate::source_state::domain::ProofFact::Expression(expression) => {
                                    let clause = program.clause(id, &scope, *expression).map_err(
                                        |refusal| {
                                            program.read_failure_at(
                                                refusal,
                                                domain.symbol,
                                                "the domain predicate",
                                            )
                                        },
                                    )?;
                                    (clause, program.clause_text(&slots, *expression))
                                }
                            };
                            program.enclosing_requires.push(clause.clone());
                            requires_text.push(text);
                            clauses.push(clause);
                        }
                        Ok(clauses)
                    })?;
                requires.extend(clauses);
            }
            let names = crate::MachineNames {
                machine: domain.name.as_str().to_owned(),
                state: "predicate".to_owned(),
                declared: typed.symbols.symbol_provenance_source_span(domain.symbol),
                formals: slot_names,
                requires: requires_text,
                ..Default::default()
            };
            let signature = Signature {
                operational: OperationalCeilings {
                    suspension: Some(false),
                    blocking: Some(false),
                    must_suspend: false,
                    must_block: false,
                    must_crash: false,
                },
                parameters,
                erased: Vec::new(),
                borrowed: Vec::new(),
                result: None,
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                termination_premises: Vec::new(),
                content_ensures: Vec::new(),
                requires,
                ensures: Vec::new(),
                crashes: CrashCeiling::DeclaredNone,
                reaches: Ceiling::Authored(Vec::new()),
                invokes: Ceiling::Authored(Vec::new()),
                termination: Termination::Silent,
                ranking: None,
            };
            Ok(crate::read::machine::MachineRow {
                signature,
                context: crate::read::machine::MachineContext {
                    names,
                    value_parameters,
                    value_arguments: Vec::new(),
                    scope: vec![(carrier_binder.symbol, carrier)],
                    source_scope: program.source_scope.clone(),
                    const_scope: Vec::new(),
                    ..Default::default()
                },
            })
        })?;
        self.callables
            .bind_machine_envelope(
                id,
                crate::publication::reach::SourceEnvelope {
                    service_reach: Vec::new(),
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: terminal_psi::TerminalCallableTermination::NotGuaranteed,
                },
            )
            .map_err(|detail| crate::publication::identity(id, detail))?;
        self.admitted_declarations.include(domain.symbol);
        let carrier = slots[0].value_type;
        if matches!(family, crate::read::carriers::CarrierFamily::Other) {
            return Ok((
                id,
                Body {
                    assembly_target_requirement: Default::default(),
                    slots: vec![carrier],
                    statements: Vec::new(),
                },
            ));
        }
        let saved_scope =
            std::mem::replace(&mut self.scope, vec![(carrier_binder.symbol, carrier)]);
        let table = &typed.expression_table;
        let boolean = self
            .operator_operand_reference(ValueType::plain(semantic_vocabulary::ScalarType::Boolean));
        let facts = typed.proof_facts.span_or_empty(domain.facts);
        let mut statements = Vec::with_capacity(facts.len());
        let mut pending = Vec::new();
        let mut conjuncts = Vec::new();
        for fact in facts {
            let expression = self.fact(id, fact)?;
            pending.clear();
            conjuncts.clear();
            pending.push(expression);
            while let Some(current) = pending.pop() {
                if !current.is_valid() {
                    continue;
                }
                if let ExpressionNode::Binary(binary) = table.expression(current)
                    && binary.operator == BinaryOperator::And
                    && self.clause_truth(current).is_none()
                {
                    self.complete_builtin_operator(id, domain.symbol, current, &[boolean; 2])?;
                    pending.push(binary.right);
                    pending.push(binary.left);
                } else {
                    conjuncts.push(current);
                }
            }
            for &conjunct in &conjuncts {
                if self.read_static_truth(
                    id,
                    domain.symbol,
                    conjunct,
                    crate::read::types::Reading::Clause,
                )? == Some(crate::read::types::TypeTruth::Known(true))
                {
                    continue;
                }
                let read = self
                    .expression(
                        id,
                        &slots,
                        conjunct,
                        Some(ValueType::plain(semantic_vocabulary::ScalarType::Boolean)),
                    )
                    .map_err(|refusal| {
                        self.read_failure_at(refusal, domain.symbol, "the domain predicate")
                    });
                match read {
                    Ok(mut expr) => {
                        crate::lower::operational::boundary(&mut expr);
                        statements.push(Statement::Evaluate {
                            expression: expr,
                            discards_result: true,
                        });
                    }
                    Err(refusal) => {
                        self.scope = saved_scope;
                        return Err(refusal);
                    }
                }
            }
        }
        self.scope = saved_scope;
        Ok((
            id,
            Body {
                assembly_target_requirement: Default::default(),
                slots: slots.into_iter().map(|slot| slot.value_type).collect(),
                statements,
            },
        ))
    }

    pub(crate) fn form_domain_predicate(&mut self, domain: &DomainDefinition) -> Checked<()> {
        let id = MachineId::new(1).expect("one is nonzero");
        let typed = self.typed;
        self.served(id, domain.symbol)?;
        if !self.has_bound_scalar_predicate(id, domain) {
            return Err(crate::publication::identity(
                id,
                "domain predicate without a supported scalar parameter telescope",
            ));
        }
        let binders = typed.domain_type_parameters(domain);
        let mut bound = Vec::with_capacity(1 + binders.len());
        let mut parameters = Vec::with_capacity(bound.capacity());
        let mut input = |symbol, scalar_type| -> Checked<()> {
            if !typed.symbols.symbols().nodes().is_valid(symbol)
                || typed.symbols.get(symbol).parent != domain.symbol
                || bound.iter().any(|(existing, _)| *existing == symbol)
            {
                return Err(crate::publication::identity(
                    id,
                    "domain predicate input without a unique declaration-owned symbol",
                ));
            }
            let value = ValueId::new(parameters.len() as u64 + 1)
                .expect("domain predicate parameter id is nonzero");
            bound.push((symbol, ScalarTerm::value(value, scalar_type)));
            parameters.push(ValueDeclaration {
                id: value,
                scalar_type,
                qualifications: ScalarQualificationSetId::ZERO,
            });
            Ok(())
        };
        let width_carrier = match crate::source_state::domain::carrier_binding(typed, domain) {
            Some(crate::source_state::domain::DomainCarrierBinding::IntegerWidth(sign)) => {
                let width_value = ValueId::new(2).expect("two is nonzero");
                let sign = match sign {
                    numerics::integer_carrier::IntegerSign::Signed => {
                        semantic_vocabulary::IntegerSign::Signed
                    }
                    numerics::integer_carrier::IntegerSign::Unsigned => {
                        semantic_vocabulary::IntegerSign::Unsigned
                    }
                };
                Some((
                    binders[0].symbol,
                    width_value,
                    semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::parameterized(
                            sign,
                            semantic_vocabulary::WidthParameter {
                                owner: id,
                                value: width_value,
                            },
                        ),
                    ),
                ))
            }
            _ => None,
        };
        let subject_type = match width_carrier {
            Some((_, _, scalar)) => scalar,
            None => self.scalar_type(id, domain.target_type)?,
        };
        input(domain.subject_symbol, subject_type)?;
        for binder in binders {
            let TypeParameterKind::Const { type_reference } = binder.kind else {
                unreachable!("has_bound_scalar_predicate requires every binder to be Const");
            };
            input(binder.symbol, self.scalar_type(id, type_reference)?)?;
            self.generic_binders.push(binder.symbol);
        }
        let saved_const_scope = if let Some((width_symbol, width_value, _)) = width_carrier {
            let saved = self.const_scope.clone();
            self.const_scope.push(crate::read::ConstBinding {
                symbol: width_symbol,
                owner: id,
                value: width_value,
                scalar_type: semantic_vocabulary::ScalarType::Integer(
                    semantic_vocabulary::IntegerType::width_binder(),
                ),
            });
            Some(saved)
        } else {
            None
        };
        self.admitted_declarations.include(domain.symbol);
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner: domain.symbol,
            result: ResultTerm::Absent("result in a domain predicate"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let subject_params: Vec<_> = parameters
            .iter()
            .map(|param| crate::body::ValueType::plain(param.scalar_type))
            .collect();
        let read = self.with_subject_clause_calls(id, subject_params, |program| {
            let facts = typed.proof_facts.span_or_empty(domain.facts);
            let mut clauses = Vec::with_capacity(facts.len());
            for fact in facts {
                let clause = match fact {
                    crate::source_state::domain::ProofFact::Membership(membership) => program
                        .runtime_membership_clause(id, &scope, membership)
                        .map_err(|refusal| {
                            program.read_failure_at(refusal, domain.symbol, "the domain predicate")
                        })?
                        .map_or(Proposition::Truth, |(clause, _)| clause),
                    crate::source_state::domain::ProofFact::Proposition(application) => program
                        .named_proposition(id, &scope, application)
                        .map(|(clause, _)| clause)
                        .map_err(|refusal| {
                            program.read_failure_at(refusal, domain.symbol, "the domain predicate")
                        })?,
                    crate::source_state::domain::ProofFact::Expression(expression) => {
                        program.clause(id, &scope, *expression).map_err(|refusal| {
                            program.read_failure_at(refusal, domain.symbol, "the domain predicate")
                        })?
                    }
                };
                program.enclosing_requires.push(clause.clone());
                clauses.push(clause);
            }
            Ok(clauses)
        });
        if let Some(saved) = saved_const_scope {
            self.const_scope = saved;
        }
        let clauses = read?;
        let predicate = crate::canonical::conjunction(clauses, id)?;
        self.predicate_definitions.push(Some(PredicateDefinition {
            symbol: domain.symbol,
            diagnostic: id,
            parameters,
            type_parameters: Vec::new(),
            body: MathematicalPredicateBody::Proposition(predicate),
        }));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::TypeParameter;
    use crate::source_state::expression::{
        BinaryOperator, ExpressionNode, TableBinaryExpression, TableNamePath,
    };
    use crate::source_state::name::Identifier;
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use numerics::arithmetic::ArithmeticDomain;
    use numerics::integer_carrier::FixedInteger;
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::ForeignIdentity;

    #[test]
    fn domain_predicate_form_classifies_broken_telescopes_and_symbols_as_foreign_identity() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let top = symbols.insert_children(
            root,
            builtin_type_symbols()
                .into_iter()
                .chain([(SymbolKind::Domain, SymbolNameRef::Static("Below"))]),
        );
        let domain_sym = top.handles().next_back().unwrap();
        let mut domain_children = symbols
            .insert_children(
                domain_sym,
                [
                    (SymbolKind::Parameter, SymbolNameRef::Static("self")),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("Limit")),
                ],
            )
            .handles();
        let self_sym = domain_children.next().unwrap();
        let limit_sym = domain_children.next().unwrap();

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u64_sym = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(64)))
            .unwrap();
        let u64_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u64_sym,
            name: Identifier::generated("u64"),
        });

        // Empty domain (no binders) fails both entry points with ForeignIdentity.
        let empty_domain = DomainDefinition {
            symbol: domain_sym,
            name: Identifier::generated("Below"),
            subject_name: Identifier::generated("self"),
            subject_symbol: self_sym,
            target_type: u64_ref,
            ..DomainDefinition::default()
        };
        let mut program = Program::new(&typed, false);
        assert_eq!(
            program
                .form_domain_predicate_for_carrier(
                    &empty_domain,
                    crate::read::carriers::CarrierFamily::Other,
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .form_domain_predicate(&empty_domain)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Positive twin: const-indexed scalar domain `Below<Limit: u64>` over `u64`
        // with `requires self < Limit` forms its two-parameter predicate definition.
        let mut self_members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut self_members, Identifier::generated("self"));
        let mut limit_members = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut limit_members, Identifier::generated("Limit"));
        let self_expr = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                symbol: self_sym,
                members: self_members,
                ..TableNamePath::default()
            }));
        let limit_expr = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                symbol: limit_sym,
                members: limit_members,
                ..TableNamePath::default()
            }));
        let lt_expr =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    left: self_expr,
                    operator: BinaryOperator::Less,
                    right: limit_expr,
                    policy: ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let limit_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: limit_sym,
            name: Identifier::generated("Limit"),
        });
        let type_parameters = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: limit_sym,
            name: Identifier::generated("Limit"),
            kind: TypeParameterKind::Const {
                type_reference: u64_ref,
            },
            bounds: Default::default(),
        }]);
        let facts = typed
            .proof_facts
            .insert_many([ProofFact::Expression(lt_expr)]);
        let valid_domain = DomainDefinition {
            symbol: domain_sym,
            name: Identifier::generated("Below"),
            subject_name: Identifier::generated("self"),
            subject_symbol: self_sym,
            type_parameters,
            target_type: u64_ref,
            index_arguments: vec![limit_ref],
            facts,
            ..DomainDefinition::default()
        };
        let mut program = Program::new(&typed, true);
        program.form_domain_predicate(&valid_domain).unwrap();
        let formed = program
            .predicate_definitions
            .last()
            .and_then(Option::as_ref)
            .expect("formed domain predicate");
        assert_eq!(formed.parameters.len(), 2);

        // Corrupt subject symbol (parent mismatch) is rejected as ForeignIdentity.
        let corrupt_subject = DomainDefinition {
            subject_symbol: root,
            ..valid_domain
        };
        let mut program = Program::new(&typed, true);
        assert_eq!(
            program
                .form_domain_predicate(&corrupt_subject)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }
}
