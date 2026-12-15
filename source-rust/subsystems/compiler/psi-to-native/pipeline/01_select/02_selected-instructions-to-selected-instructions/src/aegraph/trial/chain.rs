//! A tied copy proposal may shorten a source lifetime. The ordinary graph
//! checks still own legality, and only the emitted image decides profitability.
use super::{Arc, GraphComparison, Mutex, Observation, SelectedInstruction, Trial};
use crate::aegraph::SelectedInstructionKind;

const LIMIT: usize = 8;

fn copy(row: &SelectedInstruction) -> Option<(u32, u32)> {
    match (row.kind, row.operands.as_slice()) {
        (SelectedInstructionKind::CopyI64, [source, destination]) => {
            Some((source.virtual_register.0, destination.virtual_register.0))
        }
        _ => None,
    }
}

pub(super) fn matches(input: &[SelectedInstruction], output: &[SelectedInstruction]) -> bool {
    if !(2..=4).contains(&input.len()) || input.len() != output.len() {
        return false;
    }
    input.iter().filter_map(copy).any(|(source, first)| {
        output
            .iter()
            .filter_map(copy)
            .any(|edge| edge == (source, first))
            && input.iter().filter_map(copy).any(|(other, second)| {
                source == other
                    && first != second
                    && output
                        .iter()
                        .filter_map(copy)
                        .any(|edge| edge == (first, second))
            })
    })
}

#[derive(Debug, Default)]
pub(super) struct Chains(Vec<(u64, usize, usize, String)>);

impl Chains {
    pub(super) fn consider(&mut self, key: &str) {
        let mut fields = key.split('.');
        let (Some(machine), Some(block), Some(start)) = (
            fields.next().and_then(|field| field.parse().ok()),
            fields.next().and_then(|field| field.parse().ok()),
            fields.next().and_then(|field| field.parse().ok()),
        ) else {
            return;
        };
        if block == 0 {
            return;
        }
        self.0.push((machine, block, start, key.to_owned()));
        self.0.sort_unstable();
        self.0.dedup_by_key(|row| row.0);
        self.0.truncate(LIMIT);
    }

    pub(super) fn keys(&self) -> Vec<String> {
        self.0.iter().map(|row| row.3.clone()).collect()
    }
}

impl GraphComparison {
    pub fn begin_chains(keys: &[String]) -> Option<Self> {
        if !(1..=LIMIT).contains(&keys.len())
            || keys
                .iter()
                .enumerate()
                .any(|(index, key)| key.contains(',') || keys[..index].contains(key))
        {
            return None;
        }
        let mut trial = Trial::parse(&format!("observe,{}", keys.join(",")))?;
        trial.mode = "chain".into();
        trial.comparison = Some(Mutex::new(
            keys.iter().map(|_| Observation::default()).collect(),
        ));
        let trial = Arc::new(trial);
        let scope = worker_budget::begin_experiment(trial.clone())?;
        Some(Self { trial, scope })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aegraph::{EmitRows, SelectedInstructionId, VirtualRegisterId};
    use register_environment::baseline_target_register_environment;
    use target::NativeTarget;

    #[test]
    fn first_nonzero_block_per_machine_is_bounded_and_order_independent() {
        let mut chains = Chains::default();
        for machine in (1..=10).rev() {
            for suffix in ["10.0", "0.1", "2.10", "2.3"] {
                chains.consider(&format!("{machine}.{suffix}.4.5"));
            }
        }
        assert_eq!(
            chains.keys(),
            (1..=8)
                .map(|machine| format!("{machine}.2.3.4.5"))
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn chain_requires_both_edges_and_a_shared_source() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let edge = |source, destination| {
            rows.build_copy(
                VirtualRegisterId(source),
                VirtualRegisterId(destination),
                SelectedInstructionId(destination),
                Default::default(),
            )
        };
        let input = [edge(1, 2), edge(1, 3)];
        let output = [edge(1, 2), edge(2, 3)];
        assert!(matches(&input, &output));
        worker_budget::ExecutionBudget::with_workers(2)
            .unwrap()
            .run(|| {
                let key = "1.2.0.2.5".to_owned();
                assert!(GraphComparison::begin_chains(&[key.clone(), key.clone()]).is_none());
                for selected in [&input, &output] {
                    let comparison =
                        GraphComparison::begin_chains(std::slice::from_ref(&key)).unwrap();
                    let decision = super::super::Decision {
                        key: key.clone(),
                        mode: "chain".into(),
                        width: 2,
                    };
                    assert!(decision.inspect(target.architecture, &input, &output, false));
                    decision.outcome(Some(selected));
                    assert_eq!(comparison.matches_plan(), selected == &output);
                    decision.outcome(Some(selected));
                    assert!(!comparison.matches_plan());
                }
            });
        assert!(!matches(&input, &input));
        assert!(!matches(&[edge(1, 2), edge(4, 3)], &output));
        assert!(!matches(&input, &[edge(4, 2), edge(2, 3)]));
    }
}
