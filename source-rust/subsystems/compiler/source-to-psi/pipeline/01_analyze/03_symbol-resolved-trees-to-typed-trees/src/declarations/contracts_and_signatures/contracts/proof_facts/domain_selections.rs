use crate::source_state::deferred_refusals::DeferredRequest;
use crate::source_state::{TypedTrees, domain::ProofFact};
use diagnostics::{Diagnostic, TypingRefusalKind};

/// Select a pending membership's exact declared carrier family.
/// Missing types and ambiguous families stay deferred on their
/// real declaration owners; selecting a domain proves no membership.
pub(crate) fn normalize(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    owners: &crate::expressions::operand_owners::CohortOperandOwners,
    proof_fact_frontier: usize,
    include: impl Fn(arena::Handle<ProofFact>) -> bool,
) -> Result<(), Diagnostic> {
    use crate::declaration_selection::{
        AuthoredDeclarationSelectionKind as Kind,
        AuthoredDeclarationSelectionLateBinding as Binding,
        AuthoredDeclarationSelectionTarget as Target,
    };
    let unselected = program
        .proof_facts
        .iter_from(proof_fact_frontier)
        .filter(|(handle, _)| include(*handle))
        .filter_map(|(handle, fact)| match fact {
            ProofFact::Membership(membership)
                if !membership.domain_symbol.is_valid()
                    && membership.authored_domain_selection.is_some() =>
            {
                Some((handle, *membership))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    if unselected.is_empty() {
        return Ok(());
    }
    let mut rows = Vec::new();
    let mut updates = Vec::new();
    let mut types = crate::types::typing_queries::DeclaredExpressionTypes::default();
    let mut holders = Vec::new();
    let mut carriers = Vec::new();
    let mut name_scratch = String::new();
    let mut argument_scratch = Vec::new();
    for (handle, membership) in unselected {
        let value = membership.value;
        let source_span = program
            .proof_fact_source_span(handle)
            .or_else(|| program.expression_table.try_source_span(value))
            .unwrap_or_default();
        holders.clear();
        holders.extend(
            owners
                .expression_owners(value)
                .filter(|owner| owner.is_valid()),
        );
        if holders.is_empty() {
            return Err(
                crate::unavailable_judgment("contract membership carrier selection")
                    .with_source_span(source_span),
            );
        }
        carriers.clear();
        let mut missing = false;
        for owner in &holders {
            let found = types
                .get(program, *owner, value)
                .and_then(|reference| super::membership_carrier_type(program, reference));
            let Some(found) = found else {
                missing = true;
                continue;
            };
            let plain = |reference| {
                program
                    .type_reference_table
                    .unconstrained_type_reference(reference)
            };
            if let Some(&first) = carriers.first()
                && plain(first) != plain(found)
                && program.package_qualified_type_identity(plain(first))
                    != program.package_qualified_type_identity(plain(found))
            {
                return Err(
                    Diagnostic::error("domain membership has conflicting base types")
                        .with_refusal_kind(TypingRefusalKind::DomainMembershipInvalid)
                        .with_source_span(source_span),
                );
            }
            if !carriers.contains(&found) {
                carriers.push(found);
            }
        }
        if !missing && !carriers.is_empty() {
            let occurrence = membership
                .authored_domain_selection
                .ok_or_else(|| crate::unavailable_judgment("contract membership custody"))?;
            let selection = program
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| crate::unavailable_judgment("contract membership custody"))?;
            let authored_span = selection.source_span();
            if selection.kind() != Kind::DomainMembership
                || authored_span.span.start >= authored_span.span.end
                || !matches!(
                    selection.target(),
                    Target::LateBound(Binding::CheckedDomainMembership) | Target::Resolved(_)
                )
            {
                return Err(
                    crate::unavailable_judgment("contract membership domain custody")
                        .with_source_span(source_span),
                );
            }
            name_scratch.clear();
            for (segment_index, part) in program
                .domain_path_members(membership.domain)
                .iter()
                .enumerate()
            {
                if segment_index > 0 {
                    name_scratch.push_str("::");
                }
                name_scratch.push_str(part.as_str());
            }
            argument_scratch.clear();
            argument_scratch.extend_from_slice(
                program
                    .type_reference_table
                    .type_reference_handles(membership.domain_arguments),
            );
            let written = crate::types::type_reference::carrier_qualifications::DomainUse {
                name: name_scratch.as_str(),
                arguments: argument_scratch.as_slice(),
                reference: Some(authored_span),
                retained: symbols::SymbolHandle::invalid(),
            };
            let mut selected = None;
            for &carrier in &carriers {
                let matches = written.on_operand(source, program, carrier);
                let [domain] = matches.as_slice() else {
                    if let [first, second, ..] = matches.as_slice() {
                        return Err(Diagnostic::error(format!(
                            "ambiguous domain `{name_scratch}`: competing visible declarations `{}` and `{}`",
                            source.symbols.display_path(first.symbol, "::"),
                            source.symbols.display_path(second.symbol, "::")
                        ))
                        .with_refusal_kind(TypingRefusalKind::DomainAmbiguous)
                        .with_source_span(authored_span));
                    }
                    selected = None;
                    break;
                };
                super::check_membership_argument_count(program, domain, argument_scratch.len())
                    .map_err(|error| error.with_source_span(source_span))?;
                if selected.is_some_and(|earlier| earlier != domain.symbol) {
                    return Err(Diagnostic::error(
                        "domain membership resolves to different declarations in its base type contexts",
                    )
                    .with_refusal_kind(TypingRefusalKind::DomainMembershipInvalid)
                    .with_source_span(source_span));
                }
                selected = Some(domain.symbol);
            }
            if let Some(domain) = selected {
                updates.push((handle, occurrence, domain));
                continue;
            }
        }
        rows.extend(holders.iter().copied().map(|owner| (owner, source_span)));
    }
    for (_, occurrence, domain) in &updates {
        if let Some(resolved) = program
            .authored_declaration_selections()
            .get(*occurrence)
            .and_then(|selection| selection.target().as_resolved().copied())
        {
            if resolved.selected_symbol() != *domain {
                return Err(Diagnostic::error(
                    "internal compiler error: copied contract membership changed its resolved domain declaration",
                )
                .with_refusal_kind(TypingRefusalKind::DomainMembershipInvalid));
            }
        } else {
            program
                .finalize_authored_declaration_selection(
                    *occurrence,
                    Binding::CheckedDomainMembership,
                    *domain,
                )
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "failed to finalize contract membership domain custody: {error:?}",
                    ))
                    .with_refusal_kind(TypingRefusalKind::DomainMembershipInvalid)
                })?;
        }
    }
    for (handle, _, domain) in updates {
        let ProofFact::Membership(membership) = program.proof_facts.get_mut(handle) else {
            return Err(Diagnostic::error("domain membership changed its fact kind")
                .with_refusal_kind(TypingRefusalKind::DomainMembershipInvalid));
        };
        membership.domain_symbol = domain;
    }
    for (owner, source_span) in rows {
        program.record_deferred_refusal(
            owner,
            DeferredRequest::ContractMembershipSelection,
            source_span,
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
    use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
    use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Binding;
    use crate::source_state::data::DataDefinition;
    use crate::source_state::domain::ProofMembershipFact;
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::name::Identifier;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    /// A program with data `Held` and `Bystander`, and one
    /// membership fact whose domain selection stays late-bound.
    /// With `held`, the fact is `Held`'s `requires` clause;
    /// without it, no declaration holds the fact.
    fn unselected_membership(held: bool) -> (TypedTrees, [symbols::SymbolHandle; 2]) {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = builder.insert_children(
            root,
            [
                (SymbolKind::Data, SymbolNameRef::Static("Held")),
                (SymbolKind::Data, SymbolNameRef::Static("Bystander")),
            ],
        );
        let [holder, bystander] = [declarations.handle_at(0), declarations.handle_at(1)];
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let span = source_text::SourceSpan::new(
            source_text::SourceId::default(),
            source_text::Span::new(4, 9),
        );
        let selection = program
            .record_late_bound_authored_declaration_selection(
                span,
                Exposure::PrivateImplementation,
                Kind::DomainMembership,
                Binding::CheckedDomainMembership,
            )
            .unwrap();
        let value = program.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(1),
        ));
        let mut facts = arena::HandleSpan::empty();
        let fact = program.proof_facts.append_to_span(
            &mut facts,
            ProofFact::Membership(ProofMembershipFact {
                value,
                authored_domain_selection: Some(selection),
                ..Default::default()
            }),
        );
        program.set_proof_fact_source_span(fact, span);
        program.push_data_definition(DataDefinition {
            symbol: holder,
            name: Identifier::generated("Held"),
            requires_facts: if held {
                facts
            } else {
                arena::HandleSpan::empty()
            },
            ..Default::default()
        });
        program.push_data_definition(DataDefinition {
            symbol: bystander,
            name: Identifier::generated("Bystander"),
            ..Default::default()
        });
        (program, [holder, bystander])
    }

    #[test]
    fn pending_reference_memberships_select_the_exact_referent_carrier() {
        let program = crate::qualified_operator_home_tests::checked(&[(
            "memberships.omg",
            r#"
                domain [u8; 4]::Ascii;
                domain [u8; 16]::Ascii;
                machine short(value: @[u8; 4]) ensures value in Ascii {}
                machine long(value: @mutable [u8; 16]) ensures value in Ascii {}
            "#,
        )])
        .expect("reference membership retains its actual carrier family");
        let mut seen = Vec::new();
        for (_, fact) in program.proof_facts.iter() {
            let ProofFact::Membership(membership) = fact else {
                continue;
            };
            let occurrence = membership
                .authored_domain_selection
                .expect("written membership retains declaration custody");
            let selection = program
                .authored_declaration_selections()
                .get(occurrence)
                .expect("retained occurrence");
            assert_eq!(
                selection.target().as_resolved().unwrap().selected_symbol(),
                membership.domain_symbol
            );
            assert!(membership.semantic_domain.is_valid());
            let domain = program
                .domain_definition_for_instance(
                    membership.domain_symbol,
                    membership.semantic_domain,
                )
                .expect("the complete selected domain application");
            let crate::source_state::types::TypeReferenceNode::FixedArray { length, .. } = program
                .type_reference_table
                .type_reference(domain.target_type)
            else {
                panic!("the selected carrier is the actual fixed array")
            };
            let crate::source_state::types::FixedArrayLength::Literal(length) = length else {
                panic!("the complete capacity is retained")
            };
            seen.push(*length);
        }
        seen.sort_unstable();
        assert_eq!(seen, [4, 16]);
    }

    #[test]
    fn indexed_membership_selection_preserves_the_authored_arguments() {
        let program = crate::qualified_operator_home_tests::checked(&[(
            "indexed-membership.omg",
            r#"
                domain<Index> i64::Tagged<Index>;
                machine retains(value: @i64) ensures $value in Tagged<u32> {}
            "#,
        )])
        .expect("the indexed membership retains its complete application");
        let memberships = program
            .proof_facts
            .iter()
            .filter_map(|(_, fact)| {
                let ProofFact::Membership(membership) = fact else {
                    return None;
                };
                Some(membership)
            })
            .collect::<Vec<_>>();
        let [membership] = memberships.as_slice() else {
            panic!("one membership")
        };
        let arguments = program
            .type_reference_table
            .type_reference_handles(membership.domain_arguments);
        assert_eq!(arguments.len(), 1);
        assert_eq!(
            program.domain_arguments_for_instance(
                membership.domain_symbol,
                membership.semantic_domain
            ),
            Some(arguments)
        );
        let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } =
            program.type_reference_table.type_reference(arguments[0])
        else {
            panic!("the actual index type is retained")
        };
        assert_eq!(
            program.symbols.builtin_type_atom(*symbol),
            Some(symbols::BuiltinTypeAtom::Integer(
                numerics::integer_carrier::FixedInteger::unsigned(32)
            ))
        );
    }

    #[test]
    fn a_membership_with_another_capacity_stays_unselected() {
        let program = crate::qualified_operator_home_tests::checked(&[(
            "mismatched-membership.omg",
            r#"
                domain [u8; 4]::Ascii;
                domain [u8; 16]::Ascii;
                machine wrong(value: @[u8; 32]) ensures value in Ascii {}
            "#,
        )])
        .expect("unserved carrier selection stays on its actual declaration");
        let wrong = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "wrong")
            .unwrap();
        assert_eq!(
            program
                .deferred_refusal(wrong.symbol)
                .map(|row| row.request),
            Some(DeferredRequest::ContractMembershipSelection)
        );
        for (_, fact) in program.proof_facts.iter() {
            let ProofFact::Membership(membership) = fact else {
                continue;
            };
            assert!(!membership.domain_symbol.is_valid());
            assert!(!membership.semantic_domain.is_valid());
        }
    }

    #[test]
    fn copied_membership_cannot_change_its_authored_domain() {
        let text = r#"
            domain u32::First;
            domain u32::Second;
            machine keep(value: @u32) ensures $value in First {}
        "#;
        let mut sources = crate::source_inputs::SourceMap::default();
        let id = sources
            .add("membership-custody.omg".into(), text.to_owned())
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
        let mut request = crate::resolution::ResolutionRequest::new(syntax);
        request.sources = Some(std::sync::Arc::new(sources));
        let resolved = crate::resolution::test_support::resolve_complete(request).unwrap();
        let mut program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
        let handle = program
            .proof_facts
            .iter()
            .find_map(|(handle, fact)| matches!(fact, ProofFact::Membership(_)).then_some(handle))
            .unwrap();
        let second = program
            .domain_path_members
            .insert_many([Identifier::generated("Second")]);
        let ProofFact::Membership(membership) = program.proof_facts.get_mut(handle) else {
            panic!("one authored membership")
        };
        membership.domain = second;
        membership.domain_symbol = symbols::SymbolHandle::invalid();
        membership.semantic_domain = semantic_vocabulary::SemanticDomainId::NULL;
        let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
        let error = normalize(&resolved, &mut program, &owners, 0, |_| true).unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                TypingRefusalKind::DomainMembershipInvalid,
            )),
            "{}",
            error.message
        );
        let ProofFact::Membership(membership) = program.proof_facts.get(handle) else {
            panic!("membership retained")
        };
        assert!(!membership.domain_symbol.is_valid());
    }

    #[test]
    fn an_unselected_membership_refuses_only_the_declaration_holding_it() {
        let (mut program, [holder, bystander]) = unselected_membership(true);
        let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
        normalize(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut program,
            &owners,
            0,
            |_| true,
        )
        .unwrap();
        assert_eq!(
            program.deferred_refusal(holder).map(|row| row.request),
            Some(DeferredRequest::ContractMembershipSelection)
        );
        assert!(program.deferred_refusal(bystander).is_none());
    }

    #[test]
    fn an_unselected_membership_no_declaration_holds_still_refuses() {
        let (mut program, [holder, bystander]) = unselected_membership(false);
        let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
        let error = normalize(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut program,
            &owners,
            0,
            |_| true,
        )
        .unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                TypingRefusalKind::UnavailableJudgment,
            )),
            "{}",
            error.message
        );
        assert!(program.deferred_refusal(holder).is_none());
        assert!(program.deferred_refusal(bystander).is_none());
    }
}
