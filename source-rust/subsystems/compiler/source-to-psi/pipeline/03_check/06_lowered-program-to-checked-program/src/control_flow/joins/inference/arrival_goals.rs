// Pure-scalar predicate classification and join arrival goal construction.

use super::*;

/// Builds the `ArrivalInvariant { edge }` goal by substituting edge arguments into the
/// destination predicate (or `Truth` if none).
pub(super) fn is_pure_scalar_term_for_join(
    term: &ScalarTerm,
    join_structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
) -> bool {
    let is_join_formal = |root: semantic_vocabulary::PlaceId| {
        join_structural_parameters
            .iter()
            .any(|formal| formal.place == root)
    };
    match term {
        ScalarTerm::Value { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::Integer { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::WideInteger { .. } => true,
        ScalarTerm::BooleanNot { operand } => {
            is_pure_scalar_term_for_join(operand, join_structural_parameters)
        }
        ScalarTerm::BooleanEqual { left, right }
        | ScalarTerm::IntegerEqual { left, right, .. }
        | ScalarTerm::IntegerLessThan { left, right, .. }
        | ScalarTerm::IntegerLessOrEqual { left, right, .. }
        | ScalarTerm::IntegerBitwiseAnd { left, right, .. }
        | ScalarTerm::IntegerBitwiseOr { left, right, .. }
        | ScalarTerm::IntegerBitwiseXor { left, right, .. } => {
            is_pure_scalar_term_for_join(left, join_structural_parameters)
                && is_pure_scalar_term_for_join(right, join_structural_parameters)
        }
        ScalarTerm::WrappingIntegerShiftLeft { value, count, .. }
        | ScalarTerm::WrappingIntegerShiftRight { value, count, .. }
        | ScalarTerm::ExactIntegerShiftLeft { value, count, .. }
        | ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
            is_pure_scalar_term_for_join(value, join_structural_parameters)
                && is_pure_scalar_term_for_join(count, join_structural_parameters)
        }
        ScalarTerm::ExactIntegerAdd { left, right, .. }
        | ScalarTerm::ExactIntegerSubtract { left, right, .. }
        | ScalarTerm::ExactIntegerMultiply { left, right, .. }
        | ScalarTerm::ExactIntegerDivide { left, right, .. }
        | ScalarTerm::ExactIntegerRemainder { left, right, .. }
        | ScalarTerm::WrappingIntegerDivide { left, right, .. }
        | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
        | ScalarTerm::SaturatingIntegerDivide { left, right, .. }
        | ScalarTerm::SaturatingIntegerRemainder { left, right, .. }
        | ScalarTerm::WrappingIntegerAdd { left, right, .. }
        | ScalarTerm::SaturatingIntegerAdd { left, right, .. }
        | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
        | ScalarTerm::SaturatingIntegerSubtract { left, right, .. }
        | ScalarTerm::WrappingIntegerMultiply { left, right, .. }
        | ScalarTerm::SaturatingIntegerMultiply { left, right, .. } => {
            is_pure_scalar_term_for_join(left, join_structural_parameters)
                && is_pure_scalar_term_for_join(right, join_structural_parameters)
        }
        ScalarTerm::IntegerBitwiseNot { operand, .. }
        | ScalarTerm::IntegerWiden { operand, .. }
        | ScalarTerm::IntegerExactCast { operand, .. } => {
            is_pure_scalar_term_for_join(operand, join_structural_parameters)
        }
        ScalarTerm::BooleanField { root, .. }
        | ScalarTerm::IntegerField { root, .. }
        | ScalarTerm::IeeeFloatField { root, .. }
        | ScalarTerm::ViewExtent { root, .. }
        | ScalarTerm::ByteSequencePredicate { root, .. } => !is_join_formal(*root),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatBits { .. } => false,
    }
}

pub(in crate::control_flow::joins) fn is_pure_scalar_renameable(
    proposition: &Proposition,
    join_structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
    tables: &MachineTables,
) -> bool {
    let mut ok = true;
    fn check_prop(
        proposition: &Proposition,
        join_structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
        ok: &mut bool,
    ) {
        if !*ok {
            return;
        }
        match proposition {
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::CpuSupports(_)
            | Proposition::Atom(_) => {}
            Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                for part in parts {
                    check_prop(part, join_structural_parameters, ok);
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                check_prop(premise, join_structural_parameters, ok);
                check_prop(conclusion, join_structural_parameters, ok);
            }
            Proposition::IsMere(inner) | Proposition::Squash(inner) | Proposition::Boxed(inner) => {
                check_prop(inner, join_structural_parameters, ok);
            }
            Proposition::Equal(left, right)
            | Proposition::LessThan(left, right)
            | Proposition::LessOrEqual(left, right) => {
                if !is_pure_scalar_term_for_join(left, join_structural_parameters)
                    || !is_pure_scalar_term_for_join(right, join_structural_parameters)
                {
                    *ok = false;
                }
            }
            Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..) => {
                proposition.visit_scalar_terms(|term| {
                    if *ok && !is_pure_scalar_term_for_join(term, join_structural_parameters) {
                        *ok = false;
                    }
                });
            }
            Proposition::StructuralCaseMembership { subject, .. } => {
                let root = subject.root();
                if join_structural_parameters
                    .iter()
                    .any(|formal| formal.place == root)
                {
                    *ok = false;
                }
            }
            Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => *ok = false,
        }
    }
    check_prop(proposition, join_structural_parameters, &mut ok);
    if !ok {
        return false;
    }
    let has_join_structural_params = !join_structural_parameters.is_empty();
    proposition.visit_value_ids(|value| {
        if !ok {
            return;
        }
        match tables.values.get(value).map(|row| row.origin) {
            None => ok = false,
            Some(
                terminal_check_tables::values::ValueOrigin::StorageContent { after: None, .. }
                | terminal_check_tables::values::ValueOrigin::StorageCase { after: None, .. },
            ) if has_join_structural_params => {
                ok = false;
            }
            Some(_) => {}
        }
    });
    ok
}

pub(in crate::control_flow::joins) fn arrival_goal_reusing<'a>(
    lowered: &TerminalMachine,
    id: MachineId,
    obligation: ObligationId,
    edge: EdgeId,
    tables: &MachineTables,
    storage: &crate::places::Storage<'a>,
    invariants: &[ScalarBlockInvariant],
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    predicates: Option<&BlockPredicates<'_>>,
    prepared_targets: &mut [Option<PreparedTargetPredicate>],
    reaching_pool: &mut crate::places::ReachingPool,
) -> Checked<Proposition> {
    arrival_goal_inner(
        lowered,
        id,
        obligation,
        edge,
        tables,
        storage,
        invariants,
        references,
        predicates,
        Some(prepared_targets),
        Some(reaching_pool),
    )
}

pub(crate) fn arrival_goal<'a>(
    lowered: &TerminalMachine,
    id: MachineId,
    obligation: ObligationId,
    edge: EdgeId,
    tables: &MachineTables,
    storage: &crate::places::Storage<'a>,
    invariants: &[ScalarBlockInvariant],
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    predicates: Option<&BlockPredicates<'_>>,
) -> Checked<Proposition> {
    arrival_goal_inner(
        lowered, id, obligation, edge, tables, storage, invariants, references, predicates, None,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn arrival_goal_inner<'a>(
    lowered: &TerminalMachine,
    id: MachineId,
    obligation: ObligationId,
    edge: EdgeId,
    tables: &MachineTables,
    storage: &crate::places::Storage<'a>,
    invariants: &[ScalarBlockInvariant],
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    predicates: Option<&BlockPredicates<'_>>,
    prepared_targets: Option<&mut [Option<PreparedTargetPredicate>]>,
    reaching_pool: Option<&mut crate::places::ReachingPool>,
) -> Checked<Proposition> {
    let concerns = Construct::Obligation(obligation);
    let (target, arguments, structural) = storage.arrival(edge, concerns)?;
    let row = match predicates {
        Some(index) => index.row(target),
        None => predicate_row(tables, target),
    };
    let Some(row) = row else {
        return Ok(Proposition::Truth);
    };
    let join = block(lowered, target).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "the arrival enters a block past the end",
        )
    })?;
    let target_slot = usize::try_from(target.get() - 1).unwrap_or(usize::MAX);
    let fact = tables
        .knowledge
        .get(row)
        .map(|entry| entry.proposition)
        .ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                concerns,
                "a join predicate row has no proposition",
            )
        })?;
    let owned_target;
    let prepared = if let Some(slots) = prepared_targets
        && let Some(slot) = slots.get_mut(target_slot)
    {
        let cached_matches = matches!(slot.as_ref(), Some(entry) if entry.fact == fact);
        if !cached_matches {
            let predicate = tables.propositions.get(fact).ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "a join predicate row has no proposition",
                )
            })?;
            let mut has_structural_term = false;
            let mut entry_reads = Vec::new();
            let pure_scalar_renameable =
                is_pure_scalar_renameable(&predicate, &join.structural_parameters, tables);
            if !matches!(predicate, Proposition::Truth) {
                predicate.visit_scalar_terms(|term| {
                    if matches!(term, ScalarTerm::StructuralRead { .. }) {
                        has_structural_term = true;
                    }
                });
                for read in storage.entry_reads(join)? {
                    if predicate.any_value_id(|value| value == read.value) {
                        entry_reads.push(read);
                    }
                }
            }
            *slot = Some(PreparedTargetPredicate {
                fact,
                predicate,
                has_structural_term,
                pure_scalar_renameable,
                entry_reads,
            });
        }
        slot.as_ref().expect("populated target predicate")
    } else {
        let predicate = tables.propositions.get(fact).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                concerns,
                "a join predicate row has no proposition",
            )
        })?;
        let mut has_structural_term = false;
        let mut entry_reads = Vec::new();
        let pure_scalar_renameable =
            is_pure_scalar_renameable(&predicate, &join.structural_parameters, tables);
        if !matches!(predicate, Proposition::Truth) {
            predicate.visit_scalar_terms(|term| {
                if matches!(term, ScalarTerm::StructuralRead { .. }) {
                    has_structural_term = true;
                }
            });
            for read in storage.entry_reads(join)? {
                if predicate.any_value_id(|value| value == read.value) {
                    entry_reads.push(read);
                }
            }
        }
        owned_target = PreparedTargetPredicate {
            fact,
            predicate,
            has_structural_term,
            pure_scalar_renameable,
            entry_reads,
        };
        &owned_target
    };
    let predicate = &prepared.predicate;
    if matches!(predicate, Proposition::Truth) {
        return Ok(Proposition::Truth);
    }
    if join.parameters.len() != arguments.len() {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "the arrival's arguments do not match the join's parameters",
        ));
    }
    let erased_arguments = storage.arrival_erased(edge, concerns)?;
    if join.erased_scalar_formals.len() != erased_arguments.len() {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "the arrival's erased arguments do not match the join's erased formals",
        ));
    }
    let erased_bindings = join
        .erased_scalar_formals
        .iter()
        .zip(erased_arguments)
        .map(|(formal, term)| {
            if term.scalar_type() == formal.scalar_type {
                Ok((formal.id, term.clone()))
            } else {
                Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "erased arrival actual type differs from the join formal",
                ))
            }
        })
        .collect::<Checked<Vec<_>>>()?;
    let parameters = || {
        join.parameters
            .iter()
            .map(|parameter| parameter.id)
            .zip(arguments.iter().copied())
    };
    let actual = |value| {
        parameters()
            .find(|&(formal, _)| formal == value)
            .map_or(value, |(_, actual)| actual)
    };
    let entry_reads = prepared.entry_reads.as_slice();
    // Keep the original declared invariant as an arrival goal alongside substituted facts.
    let original = match predicates {
        Some(index) => index.authored(target),
        None => invariants
            .iter()
            .find(|row| row.machine == id && row.header == target),
    };
    if original.is_none()
        && erased_bindings.is_empty()
        && entry_reads.is_empty()
        && !prepared.has_structural_term
        && join.structural_parameters.len() == structural.len()
        && prepared.pure_scalar_renameable
        && join
            .parameters
            .iter()
            .zip(arguments)
            .all(|(formal, &actual)| {
                formal.id == actual
                    || tables.values.get(actual).is_some_and(|row| {
                        row.scalar_type == formal.scalar_type
                            && (join.structural_parameters.is_empty()
                                || !matches!(
                                    row.origin,
                                    terminal_check_tables::values::ValueOrigin::StorageContent {
                                        after: None,
                                        ..
                                    }
                                ))
                    })
            })
    {
        if parameters().all(|(formal, target)| formal == target) {
            return Ok(predicate.clone());
        }
        return rename(predicate.clone(), actual)
            .map_err(|detail| refusal(RefusalReason::ForeignIdentity, id, concerns, detail));
    }
    let renaming: Vec<_> = parameters().collect();
    let observable = !storage.edge_cleanup_writes(edge);
    let mut bindings = storage
        .at_join(
            references,
            tables,
            &join.structural_parameters,
            structural,
            &renaming,
            ProgramPoint::Edge(edge),
            concerns,
        )?
        .reading(entry_reads, observable);
    if let Some(pool) = reaching_pool {
        bindings = bindings.with_reaching_pool(pool);
    }
    let explain = |error: crate::Unbound| {
        let mut refused = error.refusal(id, concerns);
        refused.detail = format!(
            "arrival edge {} into block {}: {}",
            edge.get(),
            target.get(),
            refused.detail
        )
        .into_boxed_str();
        refused
    };
    let stated = if erased_bindings.is_empty() {
        crate::substitute_goal(predicate, &mut bindings).map_err(explain)?
    } else {
        let mut with_erased = crate::discharge::ErasedTerms {
            terms: &erased_bindings,
            runtime: &mut bindings,
        };
        crate::substitute_goal(predicate, &mut with_erased).map_err(explain)?
    };
    if let Some(original) = original {
        // Entry-to-head edges can forward an unchanged `requires` directly; changed inputs
        // must re-prove it through normal bindings.
        let forwarded = if erased_bindings.is_empty()
            && structural.iter().all(|actual| {
                actual.path.is_empty()
                    && lowered
                        .signature_structural_parameter(actual.place)
                        .is_some()
            })
            && bindings.preserves_entry_storage(edge)?
        {
            let roots: Vec<_> = join
                .structural_parameters
                .iter()
                .zip(structural)
                .map(|(formal, actual)| (formal.place, (actual.place, Vec::new())))
                .collect();
            let incoming =
                terminal_semantics::substitution::substitute_proposition_structural_places(
                    &rename(original.predicate.clone(), actual).map_err(|detail| {
                        refusal(RefusalReason::ForeignIdentity, id, concerns, detail)
                    })?,
                    roots.as_slice(),
                )
                .map_err(|detail| refusal(RefusalReason::ForeignIdentity, id, concerns, detail))?;
            lowered
                .contract
                .requires
                .contains(&incoming)
                .then_some(incoming)
        } else {
            None
        };
        let original = match forwarded {
            Some(incoming) => connective(
                crate::entry_snapshot_conjuncts(
                    &incoming,
                    &mut storage.at_entry(references, tables),
                )
                .map_err(explain)?,
                true,
            ),
            None if erased_bindings.is_empty() => {
                crate::substitute_goal(&original.predicate, &mut bindings).map_err(explain)?
            }
            None => {
                let mut with_erased = crate::discharge::ErasedTerms {
                    terms: &erased_bindings,
                    runtime: &mut bindings,
                };
                crate::substitute_goal(&original.predicate, &mut with_erased).map_err(explain)?
            }
        };
        Ok(connective(vec![stated, original], true))
    } else {
        Ok(stated)
    }
}
