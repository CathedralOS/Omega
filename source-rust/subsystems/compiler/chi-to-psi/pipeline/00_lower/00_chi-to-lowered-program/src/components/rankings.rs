// Propagates declared termination measures through intra-component helper calls
// by inverting forwarded formal arguments and substituting caller actuals, while
// leaving the completed component to prove every preserving or decreasing edge.

use super::{CallGraph, Components, index};
use crate::body::{Expression, ExpressionKind, Ranking, Signature, Strict, ValueType};
use arena::IdTable;
use semantic_vocabulary::{MachineId, ScalarType};
use terminal_check_tables::{Checked, Construct};

pub(super) fn carry(
    calls: &CallGraph<'_>,
    components: &Components,
    signatures: &mut IdTable<MachineId, Signature>,
) -> Checked<()> {
    let mut pending = Vec::new();
    for (machine, signature) in signatures.iter() {
        if signature.ranking.is_some() && !components.members(machine)?.is_empty() {
            pending.push(machine);
        }
    }
    if pending.is_empty() {
        return Ok(());
    }
    let mut forward = 0;
    let mut reverse = 0;
    let mut inputs = Vec::new();
    loop {
        // A declared subject passed unchanged into a helper remains that
        // subject. Carry those bindings before reconstructing a measure from
        // a helper's outgoing calls, which may use a newly returned value.
        while let Some(&caller) = pending.get(forward) {
            forward += 1;
            for site in calls.calls(index(caller)) {
                if !components.same_component(index(caller), index(site.callee))
                    || !site.terminal
                    || site.required_contract.is_some()
                {
                    continue;
                }
                let source =
                    terminal_check_tables::row(signatures, caller, caller, Construct::Machine)?;
                let target = terminal_check_tables::row(
                    signatures,
                    site.callee,
                    caller,
                    Construct::Machine,
                )?;
                if target.ranking.is_some() || site.arguments.len() != target.parameters.len() {
                    continue;
                }
                forwarded_inputs_into(source, target, site.arguments, &mut inputs);
                let Some(ranks) = source.ranking.as_ref().and_then(|ranks| {
                    carry_ranking(ranks, |rank| {
                        substitute(rank, source, target, |slot| {
                            let position =
                                inputs.binary_search_by_key(&slot, |(slot, _)| *slot).ok()?;
                            inputs[position].1.clone()
                        })
                    })
                }) else {
                    continue;
                };
                signatures
                    .get_mut(site.callee)
                    .expect("the callee signature was checked")
                    .ranking = Some(ranks);
                pending.push(site.callee);
            }
        }
        let Some(&callee) = pending.get(reverse) else {
            break;
        };
        reverse += 1;
        for &(caller_index, occurrence) in components.call_sites(index(callee)) {
            if !components.same_component(caller_index, index(callee)) {
                continue;
            }
            let site = &calls.sites[occurrence];
            // Public selections retain their own invocation association. They
            // cannot acquire a body witness through the direct-call route.
            if !site.terminal || site.required_contract.is_some() {
                continue;
            }
            let caller = MachineId::new(caller_index as u64 + 1)
                .expect("an existing machine index has a nonzero identity");
            let source =
                terminal_check_tables::row(signatures, caller, caller, Construct::Machine)?;
            if source.ranking.is_some() {
                continue;
            }
            let target =
                terminal_check_tables::row(signatures, callee, caller, Construct::Machine)?;
            if site.arguments.len() != target.parameters.len() {
                continue;
            }
            let Some(ranks) = target.ranking.as_ref().and_then(|ranks| {
                carry_ranking(ranks, |rank| {
                    substitute(rank, target, source, |slot| {
                        site.arguments.get(slot).cloned()
                    })
                })
            }) else {
                continue;
            };
            // Only the private measure changes. No helper receives a new
            // public termination promise or an induction hypothesis.
            signatures
                .get_mut(caller)
                .expect("the caller signature was checked")
                .ranking = Some(ranks);
            pending.push(caller);
        }
    }
    Ok(())
}

/// A helper inherits both the measure and any bounds its recursive transfers
/// must preserve. The declared range belongs to the original invocation.
fn carry_ranking(
    ranking: &Ranking,
    mut translate: impl FnMut(&Expression) -> Option<Expression>,
) -> Option<Ranking> {
    let measures = ranking
        .measures
        .iter()
        .map(&mut translate)
        .collect::<Option<Vec<_>>>()?;
    let fixed_bounds = if ranking.fixed_bounds.is_empty() {
        Vec::new()
    } else {
        ranking
            .fixed_bounds
            .iter()
            .map(&mut translate)
            .collect::<Option<Vec<_>>>()?
    };
    let mut carried = Ranking::without_range(measures);
    carried.fixed_bounds = std::sync::Arc::from(fixed_bounds);
    Some(carried)
}

/// Invert only exact formal bindings. If two target formals receive the
/// same source formal, neither is selected as that measure's identity.
#[cfg(test)]
fn forwarded_inputs(
    source: &Signature,
    target: &Signature,
    arguments: &[Expression],
) -> Vec<(usize, Option<Expression>)> {
    let mut inputs = Vec::new();
    forwarded_inputs_into(source, target, arguments, &mut inputs);
    inputs
}

fn forwarded_inputs_into(
    source: &Signature,
    target: &Signature,
    arguments: &[Expression],
    inputs: &mut Vec<(usize, Option<Expression>)>,
) {
    inputs.clear();
    if arguments.is_empty() {
        return;
    }
    for (position, argument) in arguments.iter().enumerate() {
        // Lending a whole formal again, as `head(items)` does with a view
        // formal, passes the same value under a fresh loan. The component
        // check still proves each edge preserves or decreases the measure.
        let slot = match &argument.kind {
            ExpressionKind::Slot(slot) => *slot,
            ExpressionKind::Borrow { place, .. } if place.result == argument.result => {
                let ExpressionKind::Slot(slot) = place.kind else {
                    continue;
                };
                slot
            }
            ExpressionKind::CpuSupports(_)
            | ExpressionKind::Atomic(_)
            | ExpressionKind::RegisterAccess { .. }
            | ExpressionKind::DescriptorControl(_)
            | ExpressionKind::TheoremApplication { .. }
            | ExpressionKind::SavedSubject(_)
            | ExpressionKind::TestMembership { .. }
            | ExpressionKind::Integer(_)
            | ExpressionKind::WideInteger(_)
            | ExpressionKind::Float(_)
            | ExpressionKind::Boolean(_)
            | ExpressionKind::Zero
            | ExpressionKind::MachineValue { .. }
            | ExpressionKind::ByteLiteral(_)
            | ExpressionKind::StorageLocation { .. }
            | ExpressionKind::CollectionMeasure { .. }
            | ExpressionKind::PackedInteger { .. }
            | ExpressionKind::ByteSequencePredicate { .. }
            | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::ByteElement { .. }
            | ExpressionKind::ByteWordLoad { .. }
            | ExpressionKind::CpuHint { .. }
            | ExpressionKind::ByteWordStore { .. }
            | ExpressionKind::CollectionSubslice { .. }
            | ExpressionKind::CollectionFixedArray { .. }
            | ExpressionKind::CollectionView { .. }
            | ExpressionKind::Array { .. }
            | ExpressionKind::Index { .. }
            | ExpressionKind::OwnedTemporary { .. }
            | ExpressionKind::Record { .. }
            | ExpressionKind::Field { .. }
            | ExpressionKind::Case { .. }
            | ExpressionKind::Payload { .. }
            | ExpressionKind::IsCase { .. }
            | ExpressionKind::Match { .. }
            | ExpressionKind::Block { .. }
            | ExpressionKind::Strict { .. }
            | ExpressionKind::Not(_)
            | ExpressionKind::BitwiseNot(_)
            | ExpressionKind::IntegerBitOp { .. }
            | ExpressionKind::Cast(_)
            | ExpressionKind::Requalify(_)
            | ExpressionKind::ScalarSelect { .. }
            | ExpressionKind::ScalarClassify(_)
            | ExpressionKind::ScalarDeclassify { .. }
            | ExpressionKind::ReclassifyStorage(_)
            | ExpressionKind::Establish { .. }
            | ExpressionKind::RequireValueIndices { .. }
            | ExpressionKind::ShortCircuit { .. }
            | ExpressionKind::Borrow { .. }
            | ExpressionKind::EstablishAccessReference { .. }
            | ExpressionKind::Referent(_)
            | ExpressionKind::NativeBorrow { .. }
            | ExpressionKind::EstablishActivationClaim { .. }
            | ExpressionKind::ReleaseActivationClaim { .. }
            | ExpressionKind::NativeCodeLayout { .. }
            | ExpressionKind::MachineAddress { .. }
            | ExpressionKind::Call { .. } => continue,
        };
        let Some(parameter) = source.parameters.get(slot) else {
            continue;
        };
        let Some(received) = target.parameters.get(position) else {
            continue;
        };
        if !same_shape(Some(*parameter), argument.result)
            || !same_rank_input(source, slot, target, position)
        {
            continue;
        }
        inputs.push((
            slot,
            Some(Expression {
                call_context: argument.call_context,
                kind: ExpressionKind::Slot(position),
                result: Some(*received),
                source: argument.source,
            }),
        ));
    }
    if inputs.len() <= 1 {
        return;
    }
    if !inputs.is_sorted_by_key(|(slot, _)| *slot) {
        inputs.sort_unstable_by_key(|(slot, _)| *slot);
    }
    // Deduplicate by source slot in place: if two callee formals receive the
    // same source formal, set the mapping to `None` so neither is treated as
    // an unambiguous inverse.
    let mut write = 1usize;
    for read in 1..inputs.len() {
        if inputs[read].0 == inputs[write - 1].0 {
            inputs[write - 1].1 = None;
        } else {
            if write != read {
                inputs.swap(write, read);
            }
            write += 1;
        }
    }
    inputs.truncate(write);
}

fn substitute(
    rank: &Expression,
    owner: &Signature,
    caller: &Signature,
    actuals: impl Fn(usize) -> Option<Expression> + Copy,
) -> Option<Expression> {
    let kind = match &rank.kind {
        ExpressionKind::Slot(slot) => {
            let actual = actuals(*slot)?;
            if actual.result != rank.result || !integer_input(&actual, caller) {
                return None;
            }
            return Some(actual);
        }
        ExpressionKind::Integer(value) => ExpressionKind::Integer(*value),
        ExpressionKind::Strict {
            operation: operation @ (Strict::Add | Strict::Subtract | Strict::Multiply),
            policy,
            left,
            right,
        } => ExpressionKind::Strict {
            operation: *operation,
            policy: *policy,
            left: std::sync::Arc::new(substitute(left, owner, caller, actuals)?),
            right: std::sync::Arc::new(substitute(right, owner, caller, actuals)?),
        },
        ExpressionKind::Requalify(inner) => ExpressionKind::Requalify(std::sync::Arc::new(
            substitute(inner, owner, caller, actuals)?,
        )),
        ExpressionKind::Cast(inner) => ExpressionKind::Cast(std::sync::Arc::new(substitute(
            inner, owner, caller, actuals,
        )?)),
        ExpressionKind::Field { base, field } => ExpressionKind::Field {
            base: std::sync::Arc::new(substitute_place(base, owner, caller, actuals)?),
            field: *field,
        },
        ExpressionKind::CollectionMeasure {
            base,
            measure: crate::declaration_selection::CollectionMeasure::Length,
        } => ExpressionKind::CollectionMeasure {
            base: std::sync::Arc::new(substitute_place(base, owner, caller, actuals)?),
            measure: crate::declaration_selection::CollectionMeasure::Length,
        },
        _ => return None,
    };
    Some(Expression {
        call_context: rank.call_context,
        kind,
        result: rank.result,
        source: rank.source,
    })
}

fn substitute_place(
    place: &Expression,
    owner: &Signature,
    caller: &Signature,
    actuals: impl Fn(usize) -> Option<Expression> + Copy,
) -> Option<Expression> {
    match &place.kind {
        ExpressionKind::Slot(slot) => {
            let actual = match actuals(*slot)? {
                Expression {
                    kind: ExpressionKind::Borrow { place: inner, .. },
                    ..
                } => std::sync::Arc::unwrap_or_clone(inner),
                actual => actual,
            };
            let ExpressionKind::Slot(input) = actual.kind else {
                return None;
            };
            if !same_shape(owner.parameters.get(*slot).copied(), place.result)
                || !same_rank_input(owner, *slot, caller, input)
                || caller.parameters.get(input).copied() != actual.result
                || !matches!(actual.result, Some(ValueType::Record(..)))
            {
                return None;
            }
            Some(actual)
        }
        ExpressionKind::Field { base, field } => Some(Expression {
            call_context: place.call_context,
            kind: ExpressionKind::Field {
                base: std::sync::Arc::new(substitute_place(base, owner, caller, actuals)?),
                field: *field,
            },
            result: place.result,
            source: place.source,
        }),
        _ => None,
    }
}

/// A whole slice passed to a helper retains its element count. An applied
/// element type can have distinct storage declarations in the two checking
/// machines. The transfer checks that type and the actual const arguments;
/// ranking only selects the receiving formal whose length is measured.
fn same_rank_input(from: &Signature, slot: usize, to: &Signature, position: usize) -> bool {
    let left = from.parameters.get(slot).copied();
    let right = to.parameters.get(position).copied();
    same_shape(left, right) || {
        let slice = |signature: &Signature, position| {
            signature
                .borrowed(position)
                .is_some_and(|formal| formal.referent == crate::body::BorrowedReferent::Slice)
        };
        matches!(
            (left, right),
            (Some(ValueType::Record(..)), Some(ValueType::Record(..)))
        ) && slice(from, slot)
            && slice(to, position)
    }
}

/// A measure reads a value's shape, never its loans. A view lent again to a
/// helper is the same record type applied at the helper's own regions.
fn same_shape(left: Option<ValueType>, right: Option<ValueType>) -> bool {
    match (left, right) {
        (
            Some(ValueType::Record(left, left_qualification, _)),
            Some(ValueType::Record(right, right_qualification, _)),
        ) => left == right && left_qualification == right_qualification,
        (left, right) => left == right,
    }
}

/// A copied rank may observe only the caller's formal values, using the same
/// finite expression forms that ranking lowering checks. A local, call, or
/// computed temporary cannot become an invocation-entry observation by substitution.
fn integer_input(value: &Expression, caller: &Signature) -> bool {
    if !matches!(
        value.result,
        Some(ValueType::Scalar(ScalarType::Integer(integer), _))
            if integer.width().is_some_and(|width| !matches!(width, semantic_vocabulary::IntegerWidth::Bits(0)))
    ) {
        return false;
    }
    match &value.kind {
        ExpressionKind::Slot(slot) => {
            caller.parameters.get(*slot).copied() == value.result
                && caller.borrowed(*slot).is_none()
        }
        ExpressionKind::Integer(_) => true,
        ExpressionKind::Strict {
            operation: Strict::Add | Strict::Subtract | Strict::Multiply,
            left,
            right,
            ..
        } => integer_input(left, caller) && integer_input(right, caller),
        ExpressionKind::Requalify(inner) => integer_input(inner, caller),
        ExpressionKind::Field { base, .. } => formal_place(base, caller),
        _ => false,
    }
}

fn formal_place(place: &Expression, caller: &Signature) -> bool {
    match &place.kind {
        ExpressionKind::Slot(slot) => {
            same_shape(caller.parameters.get(*slot).copied(), place.result)
                && matches!(place.result, Some(ValueType::Record(..)))
        }
        ExpressionKind::Field { base, .. } => formal_place(base, caller),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn signature(parameters: &[ValueType]) -> Signature {
        Signature {
            operational: Default::default(),
            parameters: std::sync::Arc::from(parameters),
            erased: std::sync::Arc::from([]),
            borrowed: std::sync::Arc::from([]),
            result: None,
            membership_requires: std::sync::Arc::from([]),
            membership_ensures: std::sync::Arc::from([]),
            termination_premises: std::sync::Arc::from([]),
            content_ensures: std::sync::Arc::from([]),
            requires: std::sync::Arc::from([]),
            ensures: std::sync::Arc::from([]),
            reaches: crate::Ceiling::Inferred,
            invokes: crate::Ceiling::Inferred,
            crashes: crate::body::CrashCeiling::Authored(Vec::new()),
            termination: crate::body::Termination::Silent,
            ranking: None,
        }
    }

    #[test]
    fn forwarded_rank_inputs_require_one_exact_formal() {
        let value_type = ValueType::plain(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ));
        let slot = |slot| Expression {
            call_context: None,
            kind: ExpressionKind::Slot(slot),
            result: Some(value_type),
            source: crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
        };
        let ambiguous = forwarded_inputs(
            &signature(&[value_type]),
            &signature(&[value_type, value_type]),
            &[slot(0), slot(0)],
        );
        assert!(ambiguous[0].1.is_none());
        let permuted = forwarded_inputs(
            &signature(&[value_type, value_type]),
            &signature(&[value_type, value_type]),
            &[slot(1), slot(0)],
        );
        assert!(matches!(
            permuted[0].1.as_ref().unwrap().kind,
            ExpressionKind::Slot(1)
        ));
        assert!(matches!(
            permuted[1].1.as_ref().unwrap().kind,
            ExpressionKind::Slot(0)
        ));
        let different = ValueType::plain(ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .unwrap(),
        ));
        assert!(
            forwarded_inputs(
                &signature(&[value_type]),
                &signature(&[different]),
                &[slot(0)]
            )
            .is_empty()
        );
    }

    /// `count(items: @[T]) terminates by items -> Slice::Length` hands its
    /// view to a `head(items)` state: the argument reborrows the formal, and
    /// the state's view has its own region. The state still observes that
    /// view's length, at its own formal type.
    #[test]
    fn a_reborrowed_view_carries_its_length_to_the_helper() {
        let view = |regions| {
            ValueType::Record(
                semantic_vocabulary::StructuralTypeId::new(3).unwrap(),
                crate::body::Qualification::NONE,
                crate::body::Regions(regions),
            )
        };
        let source = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let formal = |slot, ty| Expression {
            call_context: None,
            kind: ExpressionKind::Slot(slot),
            result: Some(ty),
            source,
        };
        let lent = Expression {
            call_context: None,
            kind: ExpressionKind::Borrow {
                access: language_core::ReferenceAccess::Shared,
                place: std::sync::Arc::new(formal(0, view(1))),
                home: None,
                window: None,
            },
            result: Some(view(1)),
            source,
        };
        let owner = signature(&[view(1)]);
        let helper = signature(&[view(2)]);
        let inputs = forwarded_inputs(&owner, &helper, std::slice::from_ref(&lent));
        let [(0, Some(carried))] = inputs.as_slice() else {
            panic!("the reborrowed view is the helper's subject: {inputs:?}");
        };
        assert!(matches!(carried.kind, ExpressionKind::Slot(0)));
        assert_eq!(carried.result, Some(view(2)));

        let length = |base| Expression {
            call_context: None,
            kind: ExpressionKind::CollectionMeasure {
                base: std::sync::Arc::new(base),
                measure: crate::declaration_selection::CollectionMeasure::Length,
            },
            result: Some(ValueType::plain(ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .unwrap(),
            ))),
            source,
        };
        let measure = substitute(&length(formal(0, view(1))), &owner, &helper, |_| {
            Some(carried.clone())
        })
        .expect("the helper observes the same length");
        let ExpressionKind::CollectionMeasure { base, .. } = measure.kind else {
            panic!("the carried measure is still a length");
        };
        assert_eq!(base.result, Some(view(2)));

        // A value of another record type is not the same collection.
        let other = ValueType::Record(
            semantic_vocabulary::StructuralTypeId::new(4).unwrap(),
            crate::body::Qualification::NONE,
            crate::body::Regions(2),
        );
        assert!(forwarded_inputs(&owner, &signature(&[other]), &[lent]).is_empty());
    }
}
