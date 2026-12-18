// Joins per-realization summaries for public-dispatch calls into a single conservative
// `Summary`, merging result contents, unknown paths, and parameter side effects.

use super::engine::{
    EffectObservations, ResultObservations, StorageFrame, Summary, UnobservedWrite,
};
use super::*;
use std::sync::Arc;

/// Public dispatch resolves each realization once. DescriptorDataflow can own the results
/// while the cached path borrows them directly from the machine table.
pub(super) fn join<Source: AsRef<Summary>>(
    target: &DescriptorInvocationTarget,
    mut resolve: impl FnMut(MachineId) -> Option<Source>,
) -> Option<Arc<Summary>> {
    let DescriptorInvocationTarget::Public {
        effects_machine: None,
        realizations,
        results,
        contents,
        invalidates_contents,
        ..
    } = target
    else {
        return None;
    };
    // Keep 0/1/2-realization dispatches on the stack; most public interfaces have at
    // most two realizations in a module, so we only heap-allocate for wider fan-outs.
    let mut realization_storage;
    let resolved: &[Source] = match realizations.as_slice() {
        [] => &[],
        [only] => &[resolve(*only)?],
        [first, second] => &[resolve(*first)?, resolve(*second)?],
        _ => {
            realization_storage = Vec::with_capacity(realizations.len());
            for &machine in realizations {
                realization_storage.push(resolve(machine)?);
            }
            &realization_storage
        }
    };

    let mut invalidates = *invalidates_contents;
    let mut compatible = true;
    let mut unknown = Vec::new();
    for summary in resolved.iter().map(AsRef::as_ref) {
        invalidates |= summary.invalidates_contents;
        for path in summary.result.unknown() {
            if !unknown.contains(path) {
                unknown.push(path.clone());
            }
        }
        if compatible {
            let incoming = summary.result.contents();
            compatible = incoming.len() == contents.len()
                && incoming
                    .iter()
                    .zip(contents)
                    .all(|(left, right)| left.path == right.path);
        }
    }

    // A late mismatch drops the entire result layout. Only copy paths and
    // allocate origin storage once every realization agrees on that layout.
    let mut joined_contents = Vec::new();
    if compatible {
        joined_contents.reserve_exact(contents.len());
        for (index, declared) in contents.iter().enumerate() {
            let incoming = resolved
                .iter()
                .map(|source| &source.as_ref().result.contents()[index].origins);
            let count = declared.origins.len() + incoming.clone().map(Vec::len).sum::<usize>();
            let mut origins = Vec::with_capacity(count);
            origins.extend_from_slice(&declared.origins);
            for sources in incoming {
                origins.extend_from_slice(sources);
            }
            joined_contents.push(DescriptorResultSlot {
                path: declared.path.clone(),
                origins,
            });
        }
    }
    Some(Arc::new(Summary {
        result: ResultObservations::Observed {
            slots: compatible.then(|| results.clone()),
            contents: joined_contents,
            unknown,
        },
        result_cases: Default::default(),
        effects: join_effects(resolved),
        invalidates_contents: invalidates,
        storage_frame: StorageFrame::unknown(),
    }))
}

fn join_effects(resolved: &[impl AsRef<Summary>]) -> EffectObservations {
    let summaries = || resolved.iter().map(AsRef::as_ref);
    let mut incomplete = false;
    for summary in summaries() {
        match &summary.effects {
            EffectObservations::Observed(_) => {}
            EffectObservations::Incomplete {
                unobserved: Some(_),
                ..
            } => incomplete = true,
            EffectObservations::Incomplete {
                unobserved: None, ..
            } => {
                return EffectObservations::Incomplete {
                    observed: Vec::new(),
                    unobserved: None,
                };
            }
        }
    }
    if incomplete {
        let mut writes = Vec::new();
        for summary in summaries() {
            if let EffectObservations::Incomplete {
                unobserved: Some(unknown),
                ..
            } = &summary.effects
            {
                for write in unknown {
                    if !writes.contains(write) {
                        writes.push(write.clone());
                    }
                }
            }
            for effect in summary.effects.known_writes() {
                if !writes.iter().any(|existing| {
                    existing.parameter == effect.parameter && existing.steps == effect.steps
                }) {
                    writes.push(UnobservedWrite {
                        parameter: effect.parameter,
                        steps: effect.steps.clone(),
                    });
                }
            }
        }
        return EffectObservations::Incomplete {
            observed: Vec::new(),
            unobserved: Some(writes),
        };
    }

    let mut effects: Vec<DescriptorStoredEffect> = Vec::new();
    for summary in summaries() {
        for effect in summary.effects.known_writes() {
            if !effects
                .iter()
                .any(|prior| prior.parameter == effect.parameter && prior.steps == effect.steps)
            {
                effects.push(DescriptorStoredEffect {
                    parameter: effect.parameter,
                    steps: effect.steps.clone(),
                    origins: Vec::new(),
                });
            }
        }
    }
    for effect in &mut effects {
        for summary in summaries() {
            if let Some(source) =
                summary.effects.known_writes().iter().find(|source| {
                    source.parameter == effect.parameter && source.steps == effect.steps
                })
            {
                effect.origins.extend_from_slice(&source.origins);
            } else {
                // A realization that does not write this slot leaves the caller's entry
                // contents intact, so the joined effect must retain the incoming value.
                effect
                    .origins
                    .push(DescriptorStoredOrigin::IncomingContents {
                        position: effect.parameter,
                        steps: effect.steps.clone(),
                        projection: Projection::new(&[]),
                    });
            }
        }
    }
    EffectObservations::Observed(effects)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{OperationId, ReferenceOriginExtent};

    fn slot(position: usize) -> DescriptorResultSlot {
        DescriptorResultSlot {
            path: vec![DescriptorPathSegment::FixedIndex(1)],
            origins: vec![DescriptorStoredOrigin::IncomingSlot {
                position,
                path: Vec::new(),
            }],
        }
    }

    fn dispatch(count: u64) -> DescriptorInvocation {
        DescriptorInvocation {
            native_address_arguments: Vec::new(),
            scalar_arguments: Vec::new(),
            owner: DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap()),
            target: DescriptorInvocationTarget::Public {
                effects_machine: None,
                realizations: (1..=count)
                    .map(|raw| MachineId::new(raw).unwrap())
                    .collect(),
                extent: ReferenceOriginExtent::Projected,
                results: vec![slot(0)],
                contents: vec![slot(0)],
                invalidates_contents: false,
            },
            arguments: Vec::new(),
            argument_contents: Vec::new(),
            result: None,
        }
    }

    fn realization(position: usize) -> Summary {
        Summary {
            result: ResultObservations::Observed {
                slots: None,
                contents: vec![slot(position)],
                unknown: Vec::new(),
            },
            effects: EffectObservations::Observed(Vec::new()),
            invalidates_contents: false,
            result_cases: Default::default(),
            storage_frame: StorageFrame::unknown(),
        }
    }

    #[test]
    fn dispatch_preserves_declared_origins_and_unwritten_inputs_in_target_order() {
        let mut dataflow = DescriptorDataflow::new(&[], &[][..]);
        let mut writer = realization(1);
        writer.effects = EffectObservations::Observed(vec![DescriptorStoredEffect {
            parameter: 3,
            steps: Vec::new(),
            origins: vec![DescriptorStoredOrigin::Empty],
        }]);
        dataflow
            .summaries
            .insert(MachineId::new(1).unwrap(), Some(Arc::new(writer)));
        assert!(dataflow.cached_invocation_summary(&dispatch(2)).is_none());
        dataflow
            .summaries
            .insert(MachineId::new(2).unwrap(), Some(Arc::new(realization(2))));
        for count in 0..=2 {
            let call = dispatch(count);
            for summary in [
                dataflow.invocation_summary(&call, 0).unwrap(),
                dataflow.cached_invocation_summary(&call).unwrap(),
            ] {
                assert_eq!(summary.result.slots().unwrap().len(), 1);
                let origins = &summary.result.contents()[0].origins;
                assert_eq!(origins.len(), count as usize + 1);
                for (position, origin) in origins.iter().enumerate() {
                    assert!(
                        matches!(origin, DescriptorStoredOrigin::IncomingSlot { position: actual, .. } if *actual == position)
                    );
                }
                let effects = summary.effects.observed().unwrap();
                match count {
                    0 => assert!(effects.is_empty()),
                    1 => assert!(matches!(
                        effects[0].origins.as_slice(),
                        [DescriptorStoredOrigin::Empty]
                    )),
                    _ => assert!(matches!(
                        effects[0].origins.as_slice(),
                        [
                            DescriptorStoredOrigin::Empty,
                            DescriptorStoredOrigin::IncomingContents { position: 3, .. }
                        ]
                    )),
                }
            }
        }
    }

    #[test]
    fn unlocated_writes_do_not_hide_late_path_mismatches_or_invalidation() {
        let mut first = realization(1);
        first.effects = EffectObservations::Incomplete {
            observed: Vec::new(),
            unobserved: None,
        };
        let mut mismatched = realization(3);
        let ResultObservations::Observed {
            contents, unknown, ..
        } = &mut mismatched.result
        else {
            unreachable!()
        };
        contents[0].path.clear();
        unknown.push(vec![DescriptorPathSegment::Referent]);
        let mut invalidating = realization(2);
        invalidating.invalidates_contents = true;
        let mut rows = [
            Arc::new(first),
            Arc::new(invalidating),
            Arc::new(mismatched),
        ];
        for _ in 0..2 {
            let summary = join(&dispatch(3).target, |identity| {
                rows.get(identity.get() as usize - 1)
            })
            .unwrap();
            assert!(summary.result.slots().is_none());
            assert!(summary.result.contents().is_empty());
            assert_eq!(
                summary.result.unknown(),
                &[vec![DescriptorPathSegment::Referent]]
            );
            assert!(summary.invalidates_contents);
            assert!(matches!(
                summary.effects,
                EffectObservations::Incomplete {
                    unobserved: None,
                    ..
                }
            ));
            rows.swap(1, 2);
        }
    }

    #[test]
    fn located_incomplete_dispatch_includes_known_and_unobserved_writes_once() {
        let mut first = realization(1);
        first.effects = EffectObservations::Observed(vec![DescriptorStoredEffect {
            parameter: 1,
            steps: Vec::new(),
            origins: Vec::new(),
        }]);
        let mut second = realization(2);
        second.effects = EffectObservations::Incomplete {
            observed: Vec::new(),
            unobserved: Some(vec![
                UnobservedWrite {
                    parameter: 1,
                    steps: Vec::new(),
                },
                UnobservedWrite {
                    parameter: 2,
                    steps: Vec::new(),
                },
            ]),
        };
        let rows = [Arc::new(first), Arc::new(second)];
        let summary = join(&dispatch(2).target, |identity| {
            rows.get(identity.get() as usize - 1)
        })
        .unwrap();
        let EffectObservations::Incomplete {
            unobserved: Some(writes),
            ..
        } = &summary.effects
        else {
            panic!("located writes");
        };
        assert!(writes.iter().map(|write| write.parameter).eq([1, 2]));
    }
}
